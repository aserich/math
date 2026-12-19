"""Paired three-list LPs. There are no labels or permutations in this interface.

A subset of columns accelerates the solve. All columns are priced at every
iteration and the independent certificate covers the entire LP. The candidate
is computed using HiGHS. Certificates refer to exact operations on the binary64
pair tables and A, including the rational slopes of the transform.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import lcm
import warnings

import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csc_matrix

# HiGHS accepts these settings. SciPy passes them through to its bundled solver.
_OPTIONS = dict(threads=1, parallel=False, presolve=False, time_limit=20.0,
                primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9)
GRID = 1 << 40
UNITS = 72 * GRID
ERROR = 108  # max error of any three-pair score measured in UNITS


def score(t, a):
    return np.maximum(0., np.maximum(t/2 - a/8, (2*t)/3 - 2*a/9))


def triples(m):
    ab, ac, bc = m
    return (ab[:, :, None] + ac[:, None, :] + bc[None, :, :]).reshape(-1)


def _units(x):
    # Multiplication by a power of two is exact here. Rounding contributes at
    # most half a grid unit per entry. All subsequent ops are int64.
    if not np.all(np.abs(x) <= 1024):
        raise ArithmeticError("Outside certificate range")
    return np.rint(x * GRID).astype(np.int64)


def integer_tables(s, a, linear):
    q = _units(s)
    if linear:
        return 72*q
    b = _units(np.asarray(a))
    return np.maximum(0, np.maximum(36*q - 9*b, 48*q - 16*b))


@lru_cache(maxsize=4)
def vertices(n):
    c = np.arange(n**3, dtype=np.int32)
    return np.column_stack((c//(n*n), n+(c//n)%n, 2*n+c%n))


def matrix(n, cols):
    idx = vertices(n)[cols, :].reshape(-1)
    return csc_matrix((np.ones(len(idx)), idx, np.arange(0, len(idx)+1, 3, dtype=np.int32)),
                      shape=(3*n, len(cols)))


def pool(c, n, width):
    """Start from promising columns for EACH row, plus a feasible matching."""
    if width == 0 or width >= n*n:
        return np.arange(n**3)
    costs = c.reshape((n,)*3)
    keep = np.zeros((n,)*3, bool)
    for axis in range(3):
        block = np.moveaxis(costs, axis, 0).reshape(n, -1)
        js = np.argpartition(block, -width, axis=1)[:, -width:]
        ijk = [js//n, js%n]
        ijk.insert(axis, np.arange(n)[:, None])
        keep[tuple(ijk)] = True
    i = np.arange(n)
    keep[i,i,i] = True
    return np.flatnonzero(keep)


@dataclass
class Optimum:
    cols: np.ndarray
    amounts: np.ndarray
    prices: np.ndarray
    pool: np.ndarray
    rounds: int
    pivots: int


def slacks(prices, c):
    u, v, w = prices.reshape(3, -1)
    return (u[:,None,None]+v[None,:,None]+w[None,None,:]).reshape(-1)-c


def optimize(c, n, use):
    """Maximize: row-sum constraints and nonnegative triple variables."""
    pivots = 0
    rhs = np.ones(3*n)
    for rnd in range(1, 9):
        m = matrix(n, use)
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", message="Unrecognized options.*",
                                    category=OptimizeWarning)
            res = linprog(-c[use], A_eq=m, b_eq=rhs, method="highs-ds", options=_OPTIONS)
        if not res.success:
            raise RuntimeError(f"HiGHS status {res.status} {res.message}")
        pivots += res.nit
        prices = -res.eqlin.marginals
        slack = slacks(prices, c)
        if np.min(slack) < -4e-9 and len(use) < n**3:
            missing = slack < -1e-9
            missing[use] = True
            use = np.flatnonzero(missing) if rnd < 4 else np.arange(n**3)
            continue
        if (not np.all(np.isfinite(prices)) or np.min(slack) < -5e-8
                or abs(-res.fun - prices.sum()) > 5e-7
                or np.max(np.abs(res.eqlin.residual)) > 1e-8 or np.min(res.x) < -1e-8):
            raise ArithmeticError("Primal or dual residual")
        mask = res.x > 1e-9
        return Optimum(use[mask], res.x[mask], prices, use, rnd, pivots)
    raise RuntimeError("Full pricing failed")


@dataclass
class Plan:
    cols: np.ndarray
    numer: np.ndarray
    denom: int
    inverse: tuple[int, int]

    @property
    def integral(self):
        return self.denom == 1


def rational(n, opt):
    """Prove primal feasibility and bound a right inverse of A_support^T."""
    k = len(opt.cols)
    rows = vertices(n)[opt.cols]
    if k == n:
        if not (np.max(np.abs(opt.amounts-1)) < 1e-7 and
                np.all(np.bincount(rows.ravel(), minlength=3*n) == 1)):
            raise ArithmeticError("Non-permutation")
        return Plan(opt.cols, np.ones(k, np.int64), 1, (1, 1))
    if k < n or k > 3*n-2:
        raise ArithmeticError("Invalid simplex support")
    # Convert each nonzero rational component and verify all equalities in integers.
    frac = [Fraction(float(z)).limit_denominator(2000000) for z in opt.amounts]
    den = lcm(*(q.denominator for q in frac))
    if den >= 2**45:
        raise ArithmeticError("Unexpected denominator")
    num = np.asarray([q.numerator*(den//q.denominator) for q in frac], dtype=np.int64)
    counts = np.zeros(3*n, dtype=np.int64)
    np.add.at(counts, rows, num[:,None])
    if (np.min(num) <= 0 or np.max(num)>den or not np.all(counts == den)
            or np.max(np.abs(opt.amounts-num/den)) > 1e-7):
        raise ArithmeticError("Primal rational check failed")
    # For B=A_support^T, use floats only to propose R. Verify in integers
    # ||I - B R/L||_infty < 1. Then R (B R)^(-1) is a right inverse.
    B = np.zeros((k,3*n))
    B[np.arange(k)[:,None],rows] = 1.
    L = 2**24
    T = np.linalg.solve(B @ B.T, B).T
    if not np.all(np.abs(T) <= 2**20):
        raise ArithmeticError("Unstable support")
    R = np.rint(L*T).astype(np.int64)
    residual = R[rows].sum(axis=1) - L*np.eye(k,dtype=np.int64)
    den_inv = L - int(np.abs(residual).sum(axis=1).max())
    if den_inv <= 0:
        raise ArithmeticError("Support independence unproven")
    return Plan(opt.cols, num, den, (int(np.abs(R).sum(axis=1).max()), den_inv))


def strict_bound(costs_q, p, prices):
    """A positive return value is a lower bound on exact off-support slack."""
    # Work with rounded prices as exact candidate prices. Correct them to
    # tightness using the certified right inverse. Each column uses 3 prices.
    z = 72*_units(prices)
    slack = slacks(z, costs_q)
    on = int(np.abs(slack[p.cols]).max()) + ERROR
    slack[p.cols] = np.iinfo(np.int64).max
    off = int(slack.min()) - ERROR
    num, den = p.inverse
    return (den*off - 3*num*on)/(den*UNITS)


def exact_value(s, a, linear, plan):
    """Exact rational objective for fallback comparisons of nearly tied plans."""
    n = s.shape[1]
    a = Fraction.from_float(float(a))
    def f(x):
        x = Fraction.from_float(float(x))
        return x if linear else max(0, x/2-a/8, 2*x/3-2*a/9)
    acc = Fraction(0)
    for key, amt in zip(plan.cols, plan.numer):
        i, rest = divmod(int(key), n*n)
        j, k = divmod(rest, n)
        acc += int(amt)*(f(s[0,i,j])+f(s[1,i,k])+f(s[2,j,k]))
    return acc/plan.denom


@dataclass
class Fit:
    plan: Plan
    value: float
    certificate: str
    slack: float
    alternate: Plan | None
    rounds: int
    pivots: int
    columns: int
    solves: int


def solve(s, a, linear, width=12):
    """The only inputs are the observed pair scores, energy and public settings."""
    n = s.shape[1]
    c = triples(s if linear else score(s,a))
    cq = triples(integer_tables(s, a, linear))
    init = pool(c, n, width if n>8 else 0)
    base = optimize(c,n,init)
    p = rational(n,base)
    cols = len(base.pool)
    solves, rounds, pivots = 1, base.rounds, base.pivots
    val = float(c[p.cols] @ p.numer / p.denom)
    def result(status,gap,alt=None):
        return Fit(p, val, status, gap, alt, rounds, pivots, cols, solves)
    gap = strict_bound(cq,p,base.prices)
    if gap > 0:
        return result("strict",gap)
    # Encourage columns outside the optimum, just to locate an interior
    # dual optimum. The inequality check always uses the original costs.
    for tau in (1e-5, 1e-7):
        c2 = c.copy()
        c2[p.cols] -= tau
        alt = optimize(c2,n,base.pool)
        solves += 1
        rounds += alt.rounds
        pivots += alt.pivots
        cols = max(cols,len(alt.pool))
        q = alt.prices.copy()
        q[:n] += tau
        gap = strict_bound(cq,p,q)
        if gap > 0:
            return result("strict",gap)
        other = rational(n,alt)
        if not np.array_equal(other.cols,p.cols):
            left = exact_value(s,a,linear,p)
            right = exact_value(s,a,linear,other)
            if left == right:
                return result("equal_alternative",0.,other)
            if right > left:
                raise ArithmeticError("Improving exact competitor found")
    return result("unresolved",0.)

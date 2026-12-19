"""Independent checks on small cases. All engineering seeds differ from the study."""
import os
for name in ("OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[name]="1"

import unittest
from fractions import Fraction
from itertools import permutations, product
from math import log
import numpy as np
from scipy import optimize
import warnings

import experiment as ex
import solver as lp
import integer_check as ic
import analyze


def dense(tables,a,linear):
    # Construct the entire LP from tuple indices, using an independent
    # implementation of each score. No use of the production pricing loop.
    n=len(tables[0])
    triples=list(product(range(n), repeat=3))
    c=np.array([sum(float(x) if linear else max(0,x/2-a/8,(6*x-2*a)/9)
                    for x in (tables[0,i,j],tables[1,i,k],tables[2,j,k]))
                for i,j,k in triples])
    A=np.array([[int(t[v]==r) for t in triples] for v in range(3) for r in range(n)])
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore",message="Unrecognized options.*",category=optimize.OptimizeWarning)
        sol=optimize.linprog(-c,A_eq=A,b_eq=np.ones(3*n),method="highs-ipm",
                             options={"threads":1, "parallel":False})
    assert sol.success
    return sol.x,-sol.fun


def exact_integer_ranking(tables):
    n=tables.shape[1]
    # Exhaustive integer enumeration for n <= 4.
    return sorted([(sum(tables[0,i,y[i]]+tables[1,i,z[i]]+tables[2,y[i],z[i]]
                  for i in range(n)), tuple((n*i+y[i])*n+z[i] for i in range(n)))
                  for y,z in product(permutations(range(n)),repeat=2)],reverse=True)


def logpdf(x,C):
    return -.5 * (x.shape[1]*np.linalg.slogdet(C)[1] + np.sum(x*np.linalg.solve(C,x)))


class Bench(unittest.TestCase):
    def test_plan(self):
        cells=ex.cells()
        self.assertEqual(len(cells),33)
        self.assertEqual(len(set(c.label for c in cells)),33)
        self.assertEqual(sum(c.count for c in cells),36000)
        self.assertEqual(sum(c.count for c in cells if c.design==1 and 2<c.cut<3),18000)
        for c in cells:
            if c.design!=1:
                continue
            self.assertLess(c.rho,.08)
            R=np.eye(3)*(1-c.rho)+np.full((3,3),c.rho)
            ratio=np.linalg.det(R[:2,:2])/np.linalg.det(R)
            self.assertAlmostEqual(c.cut,.5*c.d*log(ratio)/log(c.n),places=10)

    def test_seed_and_truth(self):
        c=ex.Cell(1,8,25)
        key=813775
        obs,t=ex.draw(c,21,key)
        r=np.random.default_rng([key,1,8,25,21])
        noise=r.standard_normal((3,c.n,c.d))
        source=r.standard_normal((c.n,c.d))
        raw=np.sqrt(c.rho)*source+np.sqrt(1-c.rho)*noise
        shuffles=np.array([r.permutation(c.n) for _ in range(3)])
        for i in range(c.n):
            for v,j in enumerate([i,*t[i]]):
                np.testing.assert_array_equal(obs[v,j],raw[v,shuffles[0,i]])
        self.assertFalse(np.array_equal(obs,ex.draw(c,22,key)[0]))
        self.assertFalse(np.array_equal(obs,ex.draw(ex.Cell(2,8,25),21,key)[0]))

    def test_likelihood_ratios(self):
        x=np.random.default_rng(391).normal(size=(3,4,7))
        for r in (.13,.79):
            s=ex.pairs(x,r)
            nm=np.sum(x*x,axis=-1)
            lr2,k,a=ex.ratios(s,nm,r,7)
            for i,j,z in product(range(4), repeat=3):
                vals=x[0,i],x[1,j],x[2,z]
                y=np.array(vals)
                joint=logpdf(y,np.eye(3)*(1-r)+r)-logpdf(y,np.eye(3))
                tri=k+(s[0,i,j]+s[1,i,z]+s[2,j,z]-r*r*np.sum(y*y))/a
                self.assertAlmostEqual(joint,tri,places=11)
                for m,(l,h) in enumerate(ex.PAIRS):
                    ab=y[[l,h]]
                    val=logpdf(ab,np.eye(2)*(1-r)+r)-logpdf(ab,np.eye(2))
                    self.assertAlmostEqual(lr2[m,(i,j,z)[l],(i,j,z)[h]],val,places=11)
                    Q=np.eye(3)
                    Q[l,h]=Q[h,l]=r
                    self.assertAlmostEqual(joint-val,logpdf(y,np.eye(3)*(1-r)+r)-logpdf(y,Q),places=11)

    def test_pairs_across_views(self):
        n=6
        x=np.random.default_rng(13).normal(size=(3,n,77))
        s=ex.pairs(x,.75)
        for a,b in ex.PAIRS:
            for i,j in product(range(n),repeat=2):
                self.assertAlmostEqual(s[ex.PAIRS.index((a,b)),i,j],
                                       x[a,i]@(.75*np.eye(77))@x[b,j],places=12)
        obs=np.stack([np.eye(6)*10]*3)
        obs[1]=obs[1,::-1]
        obs[2]=np.roll(obs[2],1,axis=0)
        s=ex.pairs(obs,.65)
        t=np.column_stack([np.arange(6)[::-1],(np.arange(6)+1)%6])
        est,kept,aborted=ex.layered(s,np.sum(obs**2,axis=2),.65,6,2.5)
        self.assertFalse(aborted)
        self.assertEqual(kept,6)
        np.testing.assert_array_equal(t,est)
        np.testing.assert_array_equal(t,ex.hungarian(s))
        self.assertGreater(ex.half_edge(s,t),0)
        for linear in (True,False):
            fit=lp.solve(s,6*.65**2,linear)
            self.assertEqual(fit.certificate,"strict")
            np.testing.assert_array_equal(ex.encode(t),fit.plan.cols)

    def test_dense_lp(self):
        rng=np.random.default_rng(50129)
        for n in (3,4,7,9,10):
            for _ in range(4):
                s=rng.normal(size=(3,n,n))*3+4*np.eye(n)
                for linear in (True,False):
                    q=lp.solve(s,4.,linear,width=2)
                    xx,best=dense(s,4.,linear)
                    self.assertAlmostEqual(q.value,best,places=7)
                    if q.certificate=="strict":
                        self.assertGreater(q.slack,0)
                        x=np.zeros(n**3)
                        x[q.plan.cols]=q.plan.numer/q.plan.denom
                        np.testing.assert_allclose(x,xx,atol=1e-6)

    def test_integer_bound(self):
        rng=np.random.default_rng(192070)
        for _ in range(20):
            s=rng.normal(size=(3,4,4))
            top=exact_integer_ranking(s)
            best,_,gap=ic.integer_optimum(s)
            self.assertEqual(tuple(best),top[0][1])
            self.assertGreater(gap,0.)
            self.assertLessEqual(gap,top[0][0]-top[1][0]+1e-10)

    def test_fractional_and_tied(self):
        # Eight half columns form a fractional cover with no integral realization.
        blocks=[[(0,1),(2,3),(4,5),(6,7)],[(1,2),(3,4),(5,6),(7,0)],
                [(0,4),(1,5),(2,6),(3,7)]]
        s=np.array([[[72.*bool(set(i)&set(j)) for j in blocks[b]] for i in blocks[a]]
                    for a,b in ex.PAIRS])
        for linear in (True,False):
            fit=lp.solve(s,72.,linear)
            self.assertFalse(fit.plan.integral)
            self.assertEqual(fit.certificate,"strict")
            self.assertEqual(len(fit.plan.cols),8)
            self.assertEqual(fit.plan.denom,2)
            tied=lp.solve(np.zeros((3,4,4)),0.,linear)
            self.assertEqual(tied.certificate,"equal_alternative")
            self.assertFalse(np.array_equal(tied.plan.cols,tied.alternate.cols))
        s+=np.random.default_rng(1128).normal(0,.01,s.shape)
        truth=exact_integer_ranking(s)
        best,calls,gap=ic.integer_optimum(s)
        self.assertGreater(calls,1)
        self.assertGreater(gap,0.)
        self.assertEqual(tuple(best),truth[0][1])

    def test_fixed_point_enclosure(self):
        rng=np.random.default_rng(590)
        for linear in (True,False):
            for a in (0.,.123,7.25491,88.):
                s=rng.uniform(-199,199,size=(3,3,3))
                s[0,0,0]=a/4
                s[2,2,2]=7*a/12
                costs=lp.triples(lp.integer_tables(s,a,linear))
                for col,v in enumerate(costs):
                    plan=lp.Plan(np.array([col]),np.array([1]),1,(1,1))
                    x=lp.exact_value(s,a,linear,plan)
                    self.assertLessEqual(abs(x*lp.UNITS-int(v)),Fraction(lp.ERROR))

    def test_statistics(self):
        self.assertEqual(analyze.holm([.9,.01,.1,.03]),[.9,.04,.2,.09])
        for a,b in ((9,12),(49,5),(0,0),(80,0)):
            u,v=analyze.paired(a,b,100)
            self.assertLessEqual(u,(a-b)/100)
            self.assertGreaterEqual(v,(a-b)/100)
            uu,vv=analyze.paired(b,a,100)
            self.assertAlmostEqual(u,-vv)
            self.assertAlmostEqual(v,-uu)

    def test_half_edge(self):
        rng=np.random.default_rng(4217)
        for n in (3,6):
            t=np.array([rng.permutation(n),rng.permutation(n)]).T
            s=rng.normal(size=(3,n,n))
            p=np.c_[np.arange(n),t]
            slack=[]
            for pick in product(range(n),repeat=3):
                if len(set(pick))==1:
                    continue
                excess=0.
                for m,(a,b) in enumerate(ex.PAIRS):
                    i,j=pick[a],pick[b]
                    excess+=(s[m,p[i,a],p[i,b]]+s[m,p[j,a],p[j,b]])/2-s[m,p[i,a],p[j,b]]
                slack.append(excess)
            self.assertAlmostEqual(min(slack),ex.half_edge(s,t),places=12)


if __name__=="__main__":
    unittest.main()

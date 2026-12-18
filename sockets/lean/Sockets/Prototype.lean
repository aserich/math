module
public import Sockets.Lens

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

variable [Fintype S] [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero n]
  {M : Model S Q k} {Ψ : Tests Q k} {α₀ : ℝ} [NeZero N]

def prototype (Bf : Buffers I k) (tag : Fin k → Y) (ρ : Pattern k) : Design (n+1) tag := by
  classical
  exact if h : Routed tag ρ then (Bf.canonical h).choose else 1

omit [NeZero n] [DecidableEq Y] in
theorem prototype_spec (Bf : Buffers I k) (h : Routed tag ρ) :
    Canonical Bf ρ (prototype Bf tag ρ) := by
  rw [prototype,dite_eq_left h]
  exact (Bf.canonical h).choose_spec

def sprout (Bf : Buffers I k) (tag : Fin k → Y) (ρ : Pattern k) :=
  Canonical.expand (prototype Bf tag ρ)

def actualTest (M : Model S Q k) (tag : Fin k → Y) (Bf : Buffers I k)
    (N : ℕ) (Ψ : Tests Q k) (ρ : Pattern k) :=
  ∑ j, idleFee (ρ j) *
    traceLaw M tag (cold Q k Bf.base) N Bf.slots (starObs M ρ)
      (updatedTest M (Bf.new_free Q) (sprout Bf tag ρ) (inspectAt M Ψ j))

def actualPay (M : Model S Q k) (tag : Fin k → Y) (Bf : Buffers I k)
    (N : ℕ) (ρ : Pattern k) :=
  panel M tag (Bf.base_free Q) N Bf.slots (rootPay M.prior (starObs M ρ))

def bill (M : Model S Q k) (tag : Fin k → Y) (Bf : Buffers I k)
    (N : ℕ) (Ψ : Tests Q k) (α₀ : ℝ) (ρ : Pattern k) :=
  α₀ * (pinTotal M tag (cold Q k Bf.base) N + actualPay M tag Bf N ρ) -
    actualTest M tag Bf N Ψ ρ

theorem Ready.bill_chart (l : Ready M tag b) (Bf : Buffers I k)
    (h : Balanced Ψ) (α₀ : ℝ) (N : ℕ) [NeZero N] :
    Chart (grown I) (assess (tag := tag) M (Bf.new_free Q) Ψ N α₀) (bill M tag Bf N Ψ α₀) := by
  intro ρ hr
  have hv := prototype_spec Bf hr
  refine ⟨_,hv.distinct,hv.stamp_eq,?_⟩
  have he := l.assess_exact (legal_cold _ l.ge) (Bf.base_free Q) (Bf.new_free Q)
    (φ := sprout Bf tag ρ) Bf.slots (l.star ρ) (hv.graph l) h α₀ N
  refine he.trans ?_
  unfold bill actualPay actualTest
  congr 1
  let R := traceLaw M tag (cold Q k Bf.base) N Bf.slots (starObs M ρ)
  have ht : Atomic R := l.trace_atomic (legal_cold _ l.ge) _ _ (l.star ρ)
  let F (z : Record S n tag) (j : Fin k) :=
    updatedTest M (Bf.new_free Q) (sprout Bf tag ρ) (inspectAt M Ψ j) z
  have hx (z : Record S n tag) :
      checkAt M (Bf.new_free Q) Ψ (sprout Bf tag ρ z.1) 0 z.2.2 =
        ∑ j, idleFee (ρ j) * F z j := by
    simp only [checkAt,sprout,hv.vacant_fee]
    rfl
  rw [funext hx]
  refine (ht.sum univ (fun z j => idleFee (ρ j) * F z j)).trans ?_
  exact sum_congr rfl fun j _ => ht.left (fun z => F z j) (idleFee (ρ j))

theorem Ready.bill_bound (l : Ready M tag b) (Bf : Buffers I k)
    (h : Balanced Ψ) (hc : 0 ≤ C) (hp : ∀ j μ p, |inspectAt M Ψ j μ p| ≤ C)
    (hα : |α₀| ≤ 1) (N : ℕ) [NeZero N] :
    |α₀ * pinTotal M tag (cold Q k (grown I)) N -
      (joint (chance tag (grown I))).E (bill M tag Bf N Ψ α₀)| ≤
        N * ((4*Fintype.card S + 2*(k*C))/(n+1:ℝ)) +
        (3*(k:ℝ)^3*(8*roof k b + 2*(k*C))) / ((n:ℝ)+1) := by
  have hz := l.nn
  exact (abs_sub_le _ _ _).trans (add_le_add
    (l.assess_mean (legal_cold _ l.ge) (Bf.new_free Q) h hc hp hα N)
    ((l.bill_chart Bf h α₀ N).bound (fun _ hr => hr.assess l _ _ _ _)
      (by positivity) (l.assess_swap (legal_cold _ l.ge) (Bf.new_free Q) h hc hp hα N)))

end
end Sockets


module
public import Sockets.Ideal

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable [Nonempty S] [NeZero n]

variable {Ψ : Tests Q k}

def idleAt (A : Sheet Q k n) (e : Design n tag) (x : Wire n k) : ℝ :=
  if (e⁻¹.val x).1 ∈ free A then 1 else 0

def checkAt (M : Model S Q k) (hA : (free A).Nonempty) (Ψ : Tests Q k)
    (e : Design n tag) (r : Fin n) (q : Dist (Config S n)) :=
  ∑ j, idleAt A e (r,j) * inspectAt M Ψ j (population M hA e q) (marg q r)

omit [Nonempty S] [NeZero n] in
theorem Balanced.check_ct (h : Balanced Ψ) (M : Model S Q k) (hA : (free A).Nonempty)
    (e : Design n tag) (r : Fin n) : Continuous (checkAt M hA Ψ e r) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((h.inspect_ct M i).comp ((population_ct M hA e).prodMk (marg_ct r)))

omit [Nonempty S] [NeZero n] [DecidableEq Y] in
theorem Balanced.bounded (h : Balanced Ψ) (M : Model S Q k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j μ p, |inspectAt M Ψ j μ p| ≤ C := by
  choose D hd hD using fun j => ct_bounded (h.inspect_ct M j)
  exact ⟨∑ j, D j,sum_nonneg fun j _ => hd j,
    fun j μ p => (hD j (μ,p)).trans (single_le_sum (f := D) (fun i _ => hd i) (mem_univ j))⟩

omit [Nonempty S] [NeZero n] in
theorem check_bound (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (r : Fin n) (q : Dist (Config S n)) (hc : 0 ≤ C)
    (hp : ∀ j μ p, |inspectAt M Ψ j μ p| ≤ C) :
    |checkAt M hA Ψ e r q| ≤ k*C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => C) ?_).trans_eq ?_)
  · intro j _
    rw [idleAt]
    split
    · simpa only [one_mul] using hp _ _ _
    · simpa using hc
  simp

omit [Nonempty S] [NeZero n] in
theorem Ready.check_zero (l : Ready M tag b) (h : Balanced Ψ)
    (hA : (free A).Nonempty) (e : Design n tag) (q : Dist (Config S n)) :
    ∑ r, checkAt M hA Ψ e r q = 0 := by
  let μ := population M hA e q
  let f (z : Wire n k) := idleAt A e z * inspectAt M Ψ z.2 μ (marg q z.1)
  have he (r : Fin n) (j : Fin k) : f (e.val (r,j)) =
      (if r ∈ free A then (routes tag j).E (fun i => Ψ i μ (cell M q (e.val (r,j)))) else 0) := by
    simp only [f,idleAt,deck_inv,inspectAt,l.routing,routes_equal (wire_tag e (r,j)),cell_marg,
      ite_mul,one_mul,zero_mul]
  have hv (r : Fin n) :
      ∑ j, f (e.val (r,j)) =
      if r ∈ free A then ∑ i, (routes tag i).E (fun j => Ψ i μ (cell M q (e.val (r,j)))) else 0 := by
    simp only [he]
    split
    · exact route_sum (routes_sym tag) (fun j i => Ψ i μ (cell M q (e.val (r,j))))
    simp
  have hc : ((free A).card:ℝ) ≠ 0 := by
    have := card_pos.mpr hA
    positivity
  have hu (i : Fin k) : (∑ r ∈ free A, (routes tag i).E
      (fun j => Ψ i μ (cell M q (e.val (r,j))))) = av (μ i) (Ψ i μ) * (free A).card := by
    rw [show μ i = population M hA e q i from rfl,population_av _ _ _ _ _ (h.atLaw i μ),
      target_E,lottery_E,div_mul_cancel₀ _ hc]
  change ∑ r, ∑ j, f (r,j) = _
  rw [← Fintype.sum_prod_type f,← Equiv.sum_comp e.val f,Fintype.sum_prod_type]
  simp only [hv,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [sum_comm]
  simp only [hu,← sum_mul]
  change penaltySum Ψ μ μ * _ = _
  rw [h.cancel,zero_mul]

end
end Sockets


module
public import Sockets.Limit

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {S Q Y : Type} {k n N : ℕ} {a b c ε δ h : ℝ}
  {tag : Fin k → Y} {A : Sheet Q k n} {D : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k}

variable [Fintype Q]

/-- A supporting affine function only has to support the check functional
    on lists of laws that respect the socket classes. -/
def Aligned (tag : Fin k → Y) (μ : Fin k → Trial Q) : Prop :=
  ∀ i j, tag i = tag j → μ i = μ j

def SupportsAt (M : Model S Q k) (tag : Fin k → Y) (D : Fin k → Rate Q) (a : ℝ) :=
  ∀ μ, Aligned tag μ → price μ D ≤ H M.factor μ + a

omit [Fintype Q] in
theorem install_tests {r : Fin n} (M : Model S Q k) (hr : r ∈ free A) (D : Fin k → Rate Q) :
    Install M A (Function.update A r (.tests D)) (fun _ : Fin 1 => r)
      (fun _ => testRow D) where
  inj := Function.injective_of_subsingleton _
  fresh _ := hr
  here _ := by rw [Function.update_self];rfl
  there _ h := Function.update_of_ne (h 0) _ _

variable [DecidableEq Y]

theorem same_pool (l : Ready M tag b) (hA : (free A).Nonempty) (e : Design n tag)
    (q : Selection.Dist (Config S n)) : Aligned tag (population M hA e q) := by
  intro i j h
  simp only [population,slotPrior,l.routing,target,routes_equal h]

variable [Nonempty S] [NeZero n]

theorem comparison (l : Ready M tag b) (hd : ∀ i, Block (D i) b)
    (ht : SupportsAt M tag D a) (hA : (free A).Nonempty) (N : ℕ) :
    rowBenchmark M tag hA N (H (testRow D)) ≤
      rowBenchmark M tag hA N (H M.factor) + a := by
  have hh := row_block (R := .tests D) hd l.fac
  change Block (testRow D) (roof k b) at hh
  have he (e : Design n tag) : Continuous fun q => H M.factor (population M hA e q) :=
    (H_ct l.fac.toRegular).comp (population_ct M hA e)
  unfold rowBenchmark
  rw [← (wireLaw n tag).const a,← Dist.add]
  refine (wireLaw n tag).mono fun e => ?_
  rw [← av_const (netLaw M A e N) a,← av_add _ (he e) continuous_const]
  refine av_mono _ ((H_ct hh.toRegular).comp (population_ct M hA e))
    ((he e).add continuous_const) fun q => ?_
  rw [test_fee l.ge (fun i => (hd i).toChan)]
  exact ht _ (same_pool l hA e q)

theorem swap (l : Ready M tag b) (hd : ∀ i, Block (D i) b) (ht : SupportsAt M tag D a)
    (ha : Accurate M tag n N 1 b δ ε) (v : Legal A b)
    (hs : δ*n ≤ (free A).card) {r : Fin n} (hr : r ∈ free A) :
    pinTotal M tag (Function.update A r (.tests D)) N ≤
      pinTotal M tag (Function.update A r .live) N + (a + 2*ε) := by
  let hA : (free A).Nonempty := ⟨r, hr⟩
  have hh := ha A _ v (v.replace r (R := .tests D) hd) hs hA _ _
    (install_tests M hr D) (fun _ => row_block (R := .tests D) hd l.fac)
  rw [Fin.sum_univ_one] at hh
  linarith [(abs_le.mp hh).2,(abs_le.mp (ha.live l v hs hA hr)).1,comparison l hd ht hA N]


end
end OnePool

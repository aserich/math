module
public import Cycles.Slices

@[expose] public section
namespace Cycles.Marginal
noncomputable section
open Finset MeasureTheory Filter Labels
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X] [OrderBot X]
variable (p : Dist (I → X)) (r : Priority I) (S : Finset I) (A : (I → X) → Prop)

def kernel (i : I) (x : I → X) : Dist X :=
  (p.given (slice A (before r S i) x)).image (fun y => y i)

/-- Coordinates outside S can be ignored. The ordering of S is inherited
from the fixed priority bijection and a fresh U is used at each step. -/
def sample (u : I → ℝ) : I → X :=
  (measure (fun i => (r i).val)).wf.fix (C := fun _ => X) (fun i prev =>
    (kernel p r S A i (fun j => if h : r j < r i then prev j h else ⊥)).draw (u i))

omit [LinearOrder X] [OrderBot X] in
theorem kernel_eq {i : I} {x y : I → X} (h : Same (before r S i) x y) :
    kernel p r S A i x = kernel p r S A i y := by
  unfold kernel; rw [slice_eq h]

theorem sample_eq (u : I → ℝ) (i : I) :
    sample p r S A u i = (kernel p r S A i (sample p r S A u)).draw (u i) := by
  conv => lhs; unfold sample; rw [WellFounded.fix_eq]
  congr 1
  exact kernel_eq _ _ _ _ (fun j hj => dite_eq_left (mem_before.mp hj).2)

theorem causal (i : I) {u v : I → ℝ} (h : ∀ j, r j ≤ r i → u j = v j) :
    sample p r S A u i = sample p r S A v i := by
  induction i using (measure (fun i => (r i).val)).wf.induction with
  | h i ih =>
    have he : Same (before r S i) (sample p r S A u) (sample p r S A v) :=
      fun j hj => ih j (mem_before.mp hj).2 (fun k hk => h k (hk.trans (mem_before.mp hj).2.le))
    rw [sample_eq p r S A u,sample_eq p r S A v,kernel_eq _ _ _ _ he,h i le_rfl]

theorem code : Code (sample p r S A) := by
  apply Code.pi
  intro i
  induction i using (measure (fun i => (r i).val)).wf.induction with
  | h i ih =>
    let f (u : I → ℝ) (j : I) := if r j < r i then sample p r S A u j else ⊥
    have hf : Code f := by
      apply Code.pi
      intro j
      by_cases hj : r j < r i
      · simpa only [f,ite_eq_left hj] using ih j hj
      simpa only [f,ite_eq_right hj] using
        (show Code (fun _ : I → ℝ => (⊥ : X)) from fun a => ms_const _)
    have he : (fun u => sample p r S A u i) =
        fun u => (kernel p r S A i (f u)).draw (u i) := by
      funext u
      rw [sample_eq p r S A u i]
      congr 1
      exact kernel_eq _ _ _ _ (fun j hj => (ite_eq_left (mem_before.mp hj).2).symm)
    rw [he]
    exact Dist.output_code (fun a => hf.meas (fun x => kernel p r S A i x a)) (measurable_pi_apply i)

variable {S A}

theorem step (hp : ∀ x, 0 < p x) (hs : Full A S)
    (i : I) (u : I → ℝ) (f : (I → X) → ℝ)
    (hf : ∀ x y, Same (insert i (before r S i)) x y → f x = f y) :
    ∫ t, f (sample p r S A (Function.update u i t)) ∂unitLaw =
      (p.given (slice A (before r S i) (sample p r S A u))).E f := by
  let x := sample p r S A u
  let k := kernel p r S A i x
  let g (a : X) := f (Function.update x i a)
  have he (t : ℝ) : Same (before r S i) (sample p r S A (Function.update u i t)) x := by
    intro j hj
    exact causal _ _ _ _ j (fun l hl => Function.update_of_ne
      (fun e => (hl.trans_lt (mem_before.mp hj).2).ne (congrArg r e)) _ _)
  have hh (t : ℝ) : f (sample p r S A (Function.update u i t)) = g (k.draw t) := by
    apply hf
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [sample_eq,kernel_eq _ _ _ _ (he t),Function.update_self,Function.update_self]
    exact (he t _ hj).trans (Function.update_of_ne
      (fun e => (mem_before.mp hj).2.ne (congrArg r e)) _ _).symm
  simp_rw [hh]
  rw [Dist.integral_draw]
  unfold k kernel
  rw [Dist.image_E]
  have ha : 0 < p.event (slice A (before r S i) x) := p.event_pos hp ((hs.sub (filter_subset _ _)) x)
  apply sum_congr rfl
  intro y _
  by_cases hy : slice A (before r S i) x y
  · congr 1
    apply hf
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Function.update_self ..
    exact (Function.update_of_ne (fun e => (mem_before.mp hj).2.ne (congrArg r e)) _ _).trans
      (hy.2 _ hj).symm
  change p.given (slice A (before r S i) x) y * _ = p.given (slice A (before r S i) x) y * _
  rw [p.given_out ha hy,zero_mul,zero_mul]

/-- Exact integration of every test of the retained coordinates. -/
theorem exact_sample (hp : ∀ x, 0 < p x) (hs : Full A S) (f : (I → X) → ℝ)
    (hf : ∀ x y, Same S x y → f x = f y) :
    ∫ u, f (sample p r S A u) ∂cube I = (p.given A).E f := by
  let P (T : Finset I) := T ⊆ S → (∀ i ∈ T, before r S i ⊆ T) →
    ∀ g : (I → X) → ℝ, (∀ x y, Same T x y → g x = g y) →
      ∫ u, g (sample p r S A u) ∂cube I = (p.given A).E g
  have H (T : Finset I) : P T := by
    induction T using scan_induction r r.injective with
    | base =>
      intro _ _ g hg
      have he : g = fun _ => g ⊥ := funext fun x => hg x _ (by simp [Same])
      rw [he,Dist.const,integral_const]
      simp
    | step i T ht ih =>
      intro hT hprev g hg
      have hsub : T ⊆ S := (subset_insert ..).trans hT
      have he : before r S i = T := by
        ext j
        constructor
        · intro hj
          exact (mem_insert.mp (hprev _ (mem_insert_self ..) hj)).resolve_left
            (fun e => (mem_before.mp hj).2.ne (congrArg r e))
        exact fun hj => mem_before.mpr ⟨hsub hj,ht j hj⟩
      have hc (j : I) (hj : j ∈ T) : before r S j ⊆ T := by
        intro a ha
        exact (mem_insert.mp (hprev _ (mem_insert_of_mem hj) ha)).resolve_left
          (fun e => ((mem_before.mp ha).2.trans (ht _ hj)).ne (congrArg r e))
      rw [← integrate_refresh i _ ((code p r S A).integrable _ g)]
      have ha := step p r hp hs i
      have hh (u : I → ℝ) := ha u g (by rw [he]; exact hg)
      simp_rw [hh,he]
      exact (ih hsub hc (fun x => (p.given (slice A T x)).E g)
        (fun _ _ h => by rw [slice_eq h])).trans (tower _ hp (hs.sub hsub) _)
  exact H S (Subset.refl _) (fun _ _ => filter_subset _ _) f hf

end
end Cycles.Marginal

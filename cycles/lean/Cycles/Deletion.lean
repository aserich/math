module
public import Cycles.Covariance
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section
namespace Cycles.Marginal
noncomputable section
open Finset MeasureTheory Labels
open scoped Classical symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}
  (p : Dist (I → Spin b)) (r : Priority I) (i : I) (S T : Finset I)

def mismatch (u : I → ℝ) : ℝ := if bare p r S u i ≠ bare p r T u i then 1 else 0
def loss := ∫ u, mismatch p r i S T u ∂cube I

theorem integrable_mismatch : Integrable (mismatch p r i S T) (cube I) :=
  ((code p r S (fun _ => True)).pair (code p r T (fun _ => True))).integrable _
    (fun z => if z.1 i ≠ z.2 i then (1:ℝ) else 0)

theorem loss_eq : loss p r i S T = (cube I).real {u | bare p r S u i ≠ bare p r T u i} := by
  let e := {u | bare p r S u i ≠ bare p r T u i}
  have he : MeasurableSet e := by
    let z := ((code p r S (fun _ => True)).pair (code p r T (fun _ => True))).bind
      (fun z => decide (z.1 i ≠ z.2 i))
    simpa only [e,bare,decide_eq_true_eq] using z true
  have hf : mismatch p r i S T = e.indicator (fun _ => 1) := by
    funext u; simp [mismatch,e,Set.indicator]
  rw [loss,hf,integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]

theorem triangle (W : Finset I) :
    loss p r i S T ≤ loss p r i S W + loss p r i T W := by
  unfold loss
  rw [← integral_add (integrable_mismatch ..) (integrable_mismatch ..)]
  refine integral_mono (integrable_mismatch ..) ((integrable_mismatch ..).add (integrable_mismatch ..)) ?_
  intro u
  simp only [mismatch]
  split_ifs <;> norm_num
  grind

theorem discord (v w x y : Spin b) (hv : x ≤ v ∧ v ≤ y) (hw : x ≤ w ∧ w ≤ y) :
    (if v ≠ w then (1:ℝ) else 0) ≤ score y - score x := by
  split
  next hn =>
    have hh : x.val + 1 ≤ y.val := by
      suffices x < y from this
      refine lt_of_le_of_ne (hv.1.trans hv.2) ?_
      intro e
      subst y
      exact hn ((le_antisymm hv.2 hv.1).trans (le_antisymm hw.1 hw.2))
    rw [le_sub_iff_add_le',score,score]
    exact_mod_cast hh
  exact sub_nonneg.mpr (score_mono (hv.1.trans hv.2))

variable {p i S T} {j : I} {α : ℝ}
variable (hp : ∀ x, 0 < p x) (hl : p.LSM) (hb : 1 ≤ b) (ha : 0 < α) (he : Extremes p α)
include hp hl hb ha he

theorem one_deletion (hi : i ∈ S) (hj : j ∉ S) :
    loss p r i (insert j S) S ≤ ((b:ℝ)*α^2)⁻¹ * covariance p i j := by
  let f (a : Spin b) (u : I → ℝ) := value i (sample p r S (pin j a) u)
  have hf (a : Spin b) : Integrable (f a) (cube I) := (code p r S _).integrable _ (value i)
  have hmean (a : Spin b) : ∫ u, f a u ∂cube I = mean p i j a :=
    exact_sample p r hp (pin_full hj a) (value i) (fun _ _ h => congrArg score (h _ hi))
  have hle : loss p r i (insert j S) S ≤ mean p i j ⊤ - mean p i j ⊥ := by
    rw [loss,← hmean,← hmean,← integral_sub (hf ⊤) (hf ⊥)]
    apply integral_mono (integrable_mismatch ..) ((hf ⊤).sub (hf ⊥))
    intro u
    exact discord _ _ _ _
      (sandwich hp hl r hj (subset_insert ..) (Subset.refl _) u hi)
      (sandwich hp hl r hj (Subset.refl _) (subset_insert ..) u hi)
  have hpos : 0 < (b:ℝ)*α^2 := by have : 0 < b := hb; positivity
  exact hle.trans ((le_inv_mul_iff₀ hpos).mpr (cov_bound i j hp hl hb ha he))

theorem down (hi : i ∈ T) (ht : T ⊆ S) :
    loss p r i S T ≤ ((b:ℝ)*α^2)⁻¹ * ∑ j ∈ S \ T, covariance p i j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S ⊆ T
    · have e := Subset.antisymm h ht
      subst S; simp [loss,mismatch]
    obtain ⟨j,hj,hj'⟩ := not_subset.mp h
    have hs : T ⊆ S.erase j := fun x hx => mem_erase.mpr ⟨fun e => hj' (e ▸ hx),ht hx⟩
    have hh := one_deletion r hp hl hb ha he (hs hi) (notMem_erase j S)
    rw [insert_erase hj] at hh
    have heq : S \ T = insert j (S.erase j \ T) := by
      ext x; simp only [mem_sdiff,mem_erase,mem_insert]; by_cases e : x = j <;> simp [e,hj,hj']
    rw [heq,sum_insert (by simp),mul_add]
    have htri := triangle p r i S T (S.erase j)
    have hsym : loss p r i T (S.erase j) = loss p r i (S.erase j) T := by
      simp [loss,mismatch,ne_comm]
    rw [hsym] at htri
    exact htri.trans (add_le_add hh (ih (S.erase j) (erase_ssubset hj) hs))

/-- Lemma 5. The same independent continuous uniforms drive both
conditional quantile samplers, in the inherited priority order. -/
theorem deletion (hs : i ∈ S) (ht : i ∈ T) :
    (cube I).real {u | bare p r S u i ≠ bare p r T u i} ≤
      ((b:ℝ)*α^2)⁻¹ * ∑ j ∈ S ∆ T, covariance p i j := by
  rw [← loss_eq]
  have hh := (triangle p r i S T (S ∩ T)).trans
    (add_le_add (down r hp hl hb ha he (mem_inter.mpr ⟨hs,ht⟩) inter_subset_left)
      (down r hp hl hb ha he (mem_inter.mpr ⟨hs,ht⟩) inter_subset_right))
  have e : S \ (S ∩ T) = S \ T := by ext; simp
  have e' : T \ (S ∩ T) = T \ S := by ext; simp
  have hd : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  rw [e,e',← mul_add,← sum_union hd] at hh
  exact hh

end
end Cycles.Marginal

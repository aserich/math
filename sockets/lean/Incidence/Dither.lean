module
public import Incidence.Separated
public import OnePool.Kernel

@[expose] public section
open Selection Sockets Finset Filter Topology MeasureTheory OnePool Real
noncomputable section
namespace Codes.MET
variable {Y : Type} [DecidableEq Y] {k d m n : ℕ} {a b : ℝ}


variable {X : Type} [Fintype X] [DecidableEq X]
    (e : X → Equiv.Perm X) (p : Selection.Dist X)
    {C : X → Prop} {F : Finset X} {L K : Rate X}

theorem shift_fibre (hu : ∀ x y, p x = p y) (hF : F.Nonempty)
    (he : ∀ x, C x ↔ x ∈ F) {v : X → ℝ} (hv : Fibre (fun z => e z) C v)
    {z : X} (hz : v z ≠ 0) :
    ((p : X → ℝ)*v) ∘ e z = p.E v • ((lottery hF) : X → ℝ) := by
  have hh : total (((p : X → ℝ)*v) ∘ e z) = p.E v :=
    Equiv.sum_comp (e z) (fun x => p x * v x)
  rw [← hh]
  refine flat_mass hF _ (p z * v z) fun x => ?_
  have hx := hv.2 z hz x
  rw [he x] at hx
  exact ⟨fun hm => congrArg₂ (· * ·) (hu _ z) (hx.1 hm),
    fun hn => by simp [hx.2 hn]⟩

theorem dither_section (hu : ∀ x y, p x = p y) (hF : F.Nonempty)
    (he : ∀ x, C x ↔ x ∈ F) (hl : Chan L a) {v : X → ℝ}
    (hv : Fibre (fun z => e z) C v) :
    L (fun w => weighted p entropy ((p : X → ℝ)*(v*w))) =
      p.E (fun z => v z * remaining (lottery hF) (pull L (e z))) := by
  let G (z : X) := remaining (lottery hF) (pull L (e z))
  let T := L (fun w => weighted p entropy ((p : X → ℝ)*(v*w)))
  have ht (z) (hz : v z ≠ 0) : T = p.E v * G z := by
    have hu' := shift_fibre e p hu hF he hv hz
    have hc : Continuous fun w : X → ℝ => w ∘ e z :=
      continuous_pi fun i => continuous_apply _
    have cont : Continuous fun w => weighted (lottery hF) entropy
        (((lottery hF) : X → ℝ)*(w ∘ e z)) := (wt_ct _ _ entropy_ct).comp hc
    unfold T G
    rw [remaining,(hl.lift_map (e z)).out_test _ entropy_ct,pull,push,
      ← hl.left (p.E v) cont]
    refine Supports.eq hl.supp hl.toRules
      ((wt_ct p p entropy_ct).comp ((continuous_const (y:=v)).mul continuous_id))
      ((continuous_const (y:=p.E v)).mul cont) ?_
    intro w hw
    rw [← reindex_entropy (e z),← mul_assoc]
    have hs : (((p : X → ℝ)*v)*w) ∘ e z =
        p.E v • (((lottery hF) : X → ℝ) * (w ∘ e z)) := by
      rw [← smul_mul_assoc,← hu']
      rfl
    rw [hs,weighted_scale p entropy
      (mul_nonneg (lottery hF).nn (show 0 ≤ w ∘ e z from fun x => (hw _).1)) (p.nonneg hv.1)]
    exact congrArg (p.E v * ·) (weighted_indep _ _ _ _)
  have ht' : ∃ g, T = p.E v * g := by
    by_cases h : ∃ x, v x ≠ 0
    · obtain ⟨x,hx⟩ := h
      exact ⟨_,ht x hx⟩
    have h0 : v = 0 := funext fun x => not_not.mp fun hx => h ⟨x,hx⟩
    refine ⟨0,?_⟩
    unfold T
    have hw : weighted p entropy 0 = 0 := by
      rw [weighted_eq p entropy (le_refl 0)]
      simp [total]
    simp [h0,hw,hl.toRules.zero]
  obtain ⟨g,hg⟩ := ht'
  by_cases h0 : p.E v = 0
  · have hp : ∀ x, p x * v x = 0 := by
      have hh := Finset.sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun i => p i * v i)
        (fun i _ => mul_nonneg (p.nn i) (hv.1 i))
      exact fun x => hh.mp h0 x (mem_univ _)
    change T = _
    rw [hg,h0,zero_mul,Selection.Dist.E]
    simp only [← mul_assoc,hp,zero_mul,sum_const_zero]
  change T = _
  rw [hg,← p.right]
  refine p.eq fun x => ?_
  by_cases hx : v x = 0
  · simp [hx]
  rw [mul_left_cancel₀ h0 (hg.symm.trans (ht x hx))]


/-- Average over the independent dither. No input symmetry on L is assumed. -/
theorem dither (hu : ∀ x y, p x = p y) (hF : F.Nonempty)
    (he : ∀ x, C x ↔ x ∈ F) (hl : Chan L a) (hk : Chan K b)
    (hd : Identifies (fun z => e z) C K) :
    (L ⋆ₛ K) (fun u => weighted p entropy ((p : X → ℝ)*u)) =
      p.E fun z => remaining (lottery hF) (pull L (e z)) := by
  let G (z : X) := remaining (lottery hF) (pull L (e z))
  rw [(hl.flip hk).test _ (wt_ct _ _ entropy_ct)]
  refine Eq.trans (hd _ (fun v => p.E fun z => v z * G z)
    (fun _ hv => dither_section e p hu hF he hl hv)) ?_
  rw [hk.commutes p (f:=fun v z => v z * G z) (fun z => (continuous_apply z).mul continuous_const)]
  refine p.eq fun z => ?_
  rw [hk.right _ (continuous_apply z)]
  simp [hk.coord,G]
end Codes.MET


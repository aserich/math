module

public import OddSpin.GammaIdentity

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# Uniform moving-endpoint estimate at a one-step reference

The same constant multiplies the product of the step length in
L¹ with the sum of the two distances to the reference. In particular,
there is no dependence on the number of steps in either endpoint.
-/

def lip (c : ℝ) := (1+c*exp c/2)*exp c

lemma lip_pos {c : ℝ} (hc : 0 ≤ c) : 0 < lip c := by unfold lip; positivity

variable (m : Coeff) {v c : ℝ} {B C : ℝ → ℝ} {U V : ℝ → Leaf}

lemma cost_left (hv : 0 ≤ v) (B C : ℝ → ℝ) :
    pairing 0 v (gamma m v) B C = pairing 0 v (pre m v).Γ B C :=
  eq_integral hv fun _ h => by rw [gamma_left m v h.2.le]

lemma cost_right (hc : v ≤ c) (B C : ℝ → ℝ) :
    pairing v c (gamma m v) B C = pairing v c (post m v c).Γ B C :=
  eq_integral hc fun _ h => by rw [gamma_right m v c h.1.le h.2.le]

lemma pre_gap (v : ℝ) (U V : ℝ → Leaf) :
    (pre m v).gap U V 0 = (U 0).F 0 - (V 0).F 0 := pre_at_zero _ _ _

lemma post_gap (hc : v ≤ c) (U V : ℝ → Leaf) :
    (post m v c).gap U V v = (pre m v).gap U V v := post_start _ _ _ hc _

lemma final_gap (hc : v ≤ c) (he : U c = V c) :
    (post m v c).gap U V c = 0 := by
  unfold Window.gap
  simp only [he,sub_self]
  exact (post m v c).const (t:=c) ⟨hc,le_rfl⟩ _

lemma pre_grad (_hv : 0 ≤ v) (hc : v ≤ c) (hB : Profile B)
    (hu : Run B U 0 c) (u : U c = terminal) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) v) (x : ℝ) :
    |(U t).u x-((pre m v).P t).u x| ≤ exp c*dist₁ 0 c B (reference m v) := by
  have h := hu.gradient hB (stair_ref m v).toProfile (ref_run m v c)
    (u.trans (ref_end m v c hc).symm) ⟨ht.1.le,ht.2.le.trans hc⟩ x
  rw [ref_low _ _ _ ht.2.le hc] at h
  exact h

lemma post_grad (hv : 0 ≤ v) (hc : v ≤ c) (hB : Profile B)
    (hu : Run B U 0 c) (u : U c = terminal) (t : ℝ) (ht : t ∈ Ioo v c) (x : ℝ) :
    |(U t).u x-((post m v c).P t).u x| ≤ exp c*dist₁ 0 c B (reference m v) := by
  have h := hu.gradient hB (stair_ref m v).toProfile (ref_run m v c)
    (u.trans (ref_end m v c hc).symm) ⟨hv.trans ht.1.le,ht.2.le⟩ x
  rwa [ref_high _ _ _ ht.1.le] at h

theorem step_variation (hv : 0 ≤ v) (hc : v ≤ c) (h : Stair B) (k : Stair C) :
    |stepSite c B - stepSite c C - pairing 0 c (gamma m v) B C| ≤
      lip c * (dist₁ 0 c B (reference m v) + dist₁ 0 c C (reference m v))*dist₁ 0 c B C := by
  have hc' := hv.trans hc
  obtain ⟨hu,u⟩ := solved h hc'
  obtain ⟨hw,w⟩ := solved k hc'
  have hr := (stair_ref m v).toProfile
  have hB := h.toProfile
  have hC := k.toProfile
  have hd {t : ℝ} (ht : t ∈ Icc (0:ℝ) c) := hu.gradient hB hC hw (u.trans w.symm) ht
  have h₁ := (pre m v).transport hr hB hC (ref_left m v) hv
    (hu.restrict le_rfl hc) (hw.restrict le_rfl hc)
    (pre_grad m (v:=v) (c:=c) hv hc hB hu u) (pre_grad m (v:=v) (c:=c) hv hc hC hw w)
    (fun _ ht => hd ⟨ht.1.le,ht.2.le.trans hc⟩)
  have h₂ := (post m v c).transport hr hB hC (ref_right m v c) hc
    (hu.restrict hv le_rfl) (hw.restrict hv le_rfl)
    (post_grad m (v:=v) (c:=c) hv hc hB hu u) (post_grad m (v:=v) (c:=c) hv hc hC hw w)
    (fun _ ht => hd ⟨hv.trans ht.1.le,ht.2.le⟩)
  unfold Window.estimate at h₁ h₂
  change |(pre m v).gap _ _ v - (pre m v).gap _ _ 0 + pairing 0 v _ _ _| ≤
    budget 0 v _ _ _ _ _ _ at h₁
  change |(post m v c).gap _ _ c - (post m v c).gap _ _ v + pairing v c _ _ _| ≤
    budget v c _ _ _ _ _ _ at h₂
  rw [pre_gap,← cost_left m hv] at h₁
  rw [post_gap m hc,final_gap m hc (u.trans w.symm),← cost_right m hc] at h₂
  have h₃ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [← budget_add hr hB hC] at h₃
  rw [pairing_add (gamma_cont _ _) hB hC 0 v c,← abs_neg]
  convert h₃ using 1
  · congr 1; unfold stepSite; ring
  · unfold budget lip
    rw [dist₁_comm 0 c (reference _ _) B]
    ring

end
end OddSpin.Heat

module

public import OddSpin.HeatGrid

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Mesh-independent bounds -/

variable {B C D : ℝ → ℝ} {U V Z : ℝ → Leaf} {a b c r s : ℝ}

theorem Run.value_le (hb : Profile B) (hc : Profile C) (h : Run B U a b) (k : Run C V a b)
    (hab : a ≤ b) (h₀ : U b = V b) (x : ℝ) :
    |(U a).F x - (V a).F x| ≤ dist₁ a b B C/2 := by
  let P := fun t => ∀ z, |(U t).F z - (V t).F z| ≤ dist₁ t b B C/2
  suffices P b → P a from this (by simp [P,h₀,dist₁]) x
  apply h.parts k hab (fun i j => P j → P i) (fun _ _ => id)
    (fun _ _ _ _ _ _ _ h₁ h₂ => h₁ ∘ h₂)
  intro i j _ hij _ hu hv h z
  obtain ⟨m,f,u⟩ := hu
  obtain ⟨n,g,v⟩ := hv
  have ht := (U j).value_bound (V j) m n (sub_nonneg.mpr hij.le) h z
  rw [u i ⟨le_rfl,hij.le⟩,v i ⟨le_rfl,hij.le⟩,hb.add hc i j b,flat_dist hij.le f g]
  exact ht.trans (by linarith)

theorem Run.grad_le (hb : Profile B) (hc : Profile C) (h : Run B U a b) (k : Run C V a b)
    (hab : a ≤ b) (h₀ : U b = V b) (x : ℝ) :
    |(U a).u x - (V a).u x| ≤ exp (b-a)*dist₁ a b B C := by
  let P := fun t => ∀ z, |(U t).u z - (V t).u z| ≤ exp (b-t)*dist₁ t b B C
  suffices P b → P a from this (by simp [P,h₀,dist₁]) x
  apply h.parts k hab (fun i j => P j → P i) (fun _ _ => id)
    (fun _ _ _ _ _ _ _ h₁ h₂ => h₁ ∘ h₂)
  intro i j _ hij hj hu hv h z
  obtain ⟨m,f,u⟩ := hu
  obtain ⟨n,g,v⟩ := hv
  have ht := (U j).feedback_bound (V j) m n (sub_nonneg.mpr hij.le) h z
  rw [u i ⟨le_rfl,hij.le⟩,v i ⟨le_rfl,hij.le⟩,hb.add hc i j b,flat_dist hij.le f g]
  refine ht.trans ?_
  rw [show b-i = (j-i)+(b-j) by ring,exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_add,add_comm]
  exact add_le_add (by
    have h' := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr (sub_nonneg.mpr hj))
      (mul_nonneg (sub_nonneg.mpr hij.le) (Leaf.delta_nn m n))
    simpa only [one_mul] using h') le_rfl

theorem Run.gradient (hb : Profile B) (hc : Profile C) (h : Run B U 0 c) (k : Run C V 0 c)
    (h₀ : U c = V c) {t : ℝ} (ht : t ∈ Icc (0:ℝ) c) (x : ℝ) :
    |(U t).u x - (V t).u x| ≤ exp c*dist₁ 0 c B C :=
  ((h.restrict ht.1 le_rfl).grad_le hb hc (k.restrict ht.1 le_rfl) ht.2 h₀ x).trans
    (mul_le_mul (exp_le_exp.mpr (sub_le_self c ht.1)) (hb.mono hc ht.1 ht.2)
      (dist₁_nonneg _ _ ht.2) (exp_pos _).le)

def mix (r s : ℝ) (B C : ℝ → ℝ) := fun t => r*B t+s*C t

theorem Run.joint (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1)
    (h : Run B U a b) (k : Run C V a b) (l : Run (mix r s B C) Z a b) (hab : a ≤ b)
    (h₀ : combine r s (U b) (V b) (Z b)) :
    combine r s (U a) (V a) (Z a) := by
  let P := fun t => combine r s (U t) (V t) (Z t)
  suffices P b → P a from this h₀
  apply h.triple k l hab (fun i j => P j → P i) (fun _ _ => id)
    (fun _ _ _ _ _ _ _ h₁ h₂ => h₁ ∘ h₂)
  intro i j _ hij _ hu hv hz h
  obtain ⟨m,f,u⟩ := hu
  obtain ⟨n,g,v⟩ := hv
  obtain ⟨d,p,z⟩ := hz
  obtain ⟨t,ht⟩ := exists_between hij
  have hd : d.val = r*m.val+s*n.val := by
    rw [← p _ ht,mix,f _ ht,g _ ht]
  unfold P
  rw [u i ⟨le_rfl,hij.le⟩,v i ⟨le_rfl,hij.le⟩,z i ⟨le_rfl,hij.le⟩]
  exact Joint.step hr hs hrs hd h (sub_nonneg.mpr hij.le)

lemma Profile.mix_profile (h : Profile B) (k : Profile C)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1) : Profile (mix r s B C) := by
  refine ⟨(measurable_const.mul h.meas).add (measurable_const.mul k.meas),fun t =>
    ⟨add_nonneg (mul_nonneg hr (h.range t).1) (mul_nonneg hs (k.range t).1),?_⟩⟩
  unfold mix
  linarith [mul_le_mul_of_nonneg_left (h.range t).2 hr, mul_le_mul_of_nonneg_left (k.range t).2 hs]

lemma Stair.mixture (h : Stair B) (k : Stair C) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r+s = 1) : Stair (mix r s B C) := by
  have hp := h.mix_profile k.toProfile hr hs hrs
  obtain ⟨S,hS,h⟩ := h.pieces
  obtain ⟨T,hT,k⟩ := k.pieces
  refine ⟨hp,S∪T,hS.union hT,fun a b hab hd => ?_⟩
  obtain ⟨m,f⟩ := h _ _ hab (hd.mono_right subset_union_left)
  obtain ⟨n,g⟩ := k _ _ hab (hd.mono_right subset_union_right)
  obtain ⟨t,ht⟩ := exists_between hab
  refine ⟨⟨_,hp.range t⟩,fun v hv => ?_⟩
  change r*B v+s*C v = r*B t+s*C t
  rw [f _ hv,g _ hv,f _ ht,g _ ht]

theorem step_lip (h : Stair B) (k : Stair C) (hc : 0 ≤ c) :
    |stepSite c B - stepSite c C| ≤ dist₁ 0 c B C/2 :=
  (solved h hc).1.value_le h.toProfile k.toProfile (solved k hc).1 hc
    ((solved h hc).2.trans (solved k hc).2.symm) _

theorem step_convex (h : Stair B) (k : Stair C) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1) :
    stepSite c (mix r s B C) ≤ r*stepSite c B+s*stepSite c C := by
  obtain ⟨hu,u⟩ := solved h hc
  obtain ⟨hv,v⟩ := solved k hc
  obtain ⟨hw,w⟩ := solved (h.mixture k hr hs hrs) hc
  have hj := hu.joint hr hs hrs hv hw hc (by rw [u,v,w]; exact Joint.terminal_combine hr hs hrs _)
  simpa only [stepSite,mul_zero,add_zero] using hj 0 0

end
end OddSpin.Heat

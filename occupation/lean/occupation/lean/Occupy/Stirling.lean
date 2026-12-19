module
public import Occupy.Prefactor
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

open Stirling

theorem scaled_stirling (hn : 0 < n) :
    scaled n = √(2*n:ℝ) * stirlingSeq n := by
  have hh : (0:ℝ)<n := by positivity
  rw [scaled,stirlingSeq,exp_sub,exp_nat_mul,exp_log hh,div_pow,exp_one_pow]
  field_simp

theorem ratioD_rule (hd : 0 < d) (hn : 0 < n) :
    ratioD d n = √(d:ℝ) * (stirlingSeq (d*n) / stirlingSeq n) := by
  rw [ratioD,scaled_stirling (Nat.mul_pos hd hn),scaled_stirling hn,Nat.cast_mul,
    show (2:ℝ)*(d*n) = d*(2*n) by ring,Real.sqrt_mul (by positivity)]
  have he : 0 < √(2*n:ℝ) := by positivity
  rw [mul_assoc,mul_div_assoc, mul_div_mul_left _ _ he.ne']

theorem ratioD_limit (hd : 0 < d) : Tendsto (ratioD d) atTop (𝓝 √(d:ℝ)) := by
  have he : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id
  have h := tendsto_stirlingSeq_sqrt_pi
  have hp : (√π:ℝ) ≠ 0 := by positivity
  have h' := (((h.comp he).div h hp).const_mul √(d:ℝ))
  rw [div_self hp,mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (ratioD_rule hd hn).symm

theorem front_limit {ι : Type*} {l : Filter ι} {f g : ι → ℕ}
    (hd : 0 < d) (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun n => front d (f n) (g n)) l (𝓝 √(d:ℝ)) := by
  have hu := ratioD_limit hd
  have hi := tendsto_atTop_mono (fun n => Nat.le_add_right (f n) (g n)) hf
  have hp : √(d:ℝ) ≠ 0 := by positivity
  have hh := ((hu.comp hf).mul (hu.comp hg)).div (hu.comp hi) hp
  rw [mul_div_cancel_right₀ _ hp] at hh
  exact hh

theorem upper_inv {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) (hx : 0 < x)
    (ht : Tendsto f atTop (𝓝 x)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, f n ≤ B ∧ (f n)⁻¹ ≤ B := by
  obtain ⟨b,hb⟩ := ht.bddAbove_range
  obtain ⟨c,hc⟩ := (ht.inv₀ hx.ne').bddAbove_range
  refine ⟨max b c,lt_max_of_lt_left ((hf 0).trans_le (hb (Set.mem_range_self 0))),?_⟩
  exact fun n => ⟨le_max_of_le_left (hb (Set.mem_range_self n)),
                  le_max_of_le_right (hc (Set.mem_range_self n))⟩

theorem front_bound (hd : 0 < d) :
    ∃ B : ℝ, 0 < B ∧ ∀ a b, front d a b ≤ B ∧ (front d a b)⁻¹ ≤ B := by
  obtain ⟨u,hu,h⟩ := upper_inv (ratioD_pos d) (by positivity) (ratioD_limit hd)
  refine ⟨u*u*u,by positivity,?_⟩
  intro a b
  have down (a : ℝ) (_ha : 0 < a) (a' : a ≤ u) (b : ℝ) (hb : 0 < b)
      (b' : b ≤ u) (c : ℝ) (hc : 0 < c) (c' : c ≤ u) : a*b*c ≤ u*u*u :=
    mul_le_mul (mul_le_mul a' b' hb.le hu.le) c' hc.le (mul_nonneg hu.le hu.le)
  unfold front
  rw [div_eq_mul_inv,mul_inv,mul_inv,inv_inv]
  constructor
  · exact down _ (ratioD_pos _ _) (h a).1 _ (ratioD_pos _ _) (h b).1 _
      (inv_pos.mpr (ratioD_pos _ _)) (h (a+b)).2
  exact down _ (inv_pos.mpr (ratioD_pos _ _)) (h a).2 _ (inv_pos.mpr (ratioD_pos _ _))
    (h b).2 _ (ratioD_pos _ _) (h (a+b)).1
end
end Occupy

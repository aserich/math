module
public import Occupy.Tilt

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

theorem grow {ι : Type*} {l : Filter ι} {f g : ι → ℕ} (ht : 0 < t)
    (hh : ∀ i, (f i:ℝ) * t ≤ (d:ℝ) * g i) (hf : Tendsto f l atTop) (hd : 0 < d) :
    Tendsto g l atTop := by
  apply tendsto_atTop.mpr
  intro N
  have hw := (tendsto_natCast_atTop_atTop.comp hf).atTop_mul_const ht
  filter_upwards [hw.eventually (eventually_ge_atTop ((d:ℝ) * N))] with i hi
  have he := le_of_mul_le_mul_left ((show (d:ℝ)*N ≤ (f i:ℝ)*t from hi).trans (hh i))
    (show (0:ℝ) < d by positivity)
  exact_mod_cast he

theorem interior_pre (P : Params r s d) (ht : 0 < t) :
    ∃ δ > 0, ∀ᶠ A in large r s d, ∀ j ∈ support A, |diff A j| ≤ δ →
      pre A j ≤ √(d:ℝ) + t := by
  have hr := mid_left P.hr P.hs
  have hs := mid_right P.hr P.hs
  have hx := mid_pos P.hr P.hs
  let δ := min (mid r s) (min (r-mid r s) (s-mid r s))/2
  have hu : 0 < δ := by unfold δ; have := sub_pos.mpr hr; have := sub_pos.mpr hs; positivity
  have hv : 2*δ ≤ min (mid r s) (min (r-mid r s) (s-mid r s)) := by
    unfold δ
    linarith
  obtain ⟨hi,hj,hk⟩ := (le_min_iff.trans (and_congr_right (fun _ => le_min_iff))).mp hv
  let X := {p : Batch r s d × ℕ // p.2 ∈ support p.1 ∧ |diff p.1 p.2| ≤ δ}
  let l := comap (fun p : X => p.val.1) (large r s d)
  have he : Tendsto (fun p : X => p.val.1) l (large r s d) := tendsto_comap
  have hm := (many _ _ _).comp he
  have h1 : Tendsto (fun p : X => p.val.2) l atTop := by
    apply grow hu _ hm P.hd
    intro p
    have gh := (abs_le.mp p.property.2).1
    unfold diff at gh
    rw [← loc_mul p.val.1 p.val.2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : Tendsto (fun p : X => p.val.1.a-p.val.2) l atTop := by
    apply grow hu _ hm P.hd
    intro p
    have gh := (abs_le.mp p.property.2).2
    unfold diff at gh
    rw [Nat.cast_sub (in_support.mp p.property.1).1,mul_sub,Batch.ones,← loc_mul p.val.1 p.val.2,← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : Tendsto (fun p : X => p.val.1.b-p.val.2) l atTop := by
    apply grow hu _ hm P.hd
    intro p
    have gh := (abs_le.mp p.property.2).2
    unfold diff at gh
    rw [Nat.cast_sub (in_support.mp p.property.1).2,mul_sub,Batch.zeros,← loc_mul p.val.1 p.val.2,← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd := P.hd
  have h4 := ((front_limit hd h1 h2).mul (front_limit hd h1 h3)).div
    ((front_batch P).comp he) (by positivity)
  rw [mul_div_cancel_right₀ _ (by positivity)] at h4
  have g : ∀ᶠ p in l, pre p.val.1 p.val.2 ≤ √(d:ℝ)+t :=
    (h4.eventually (gt_mem_nhds (lt_add_of_pos_right _ ht))).mono (fun _ h => le_of_lt h)
  refine ⟨δ,hu,?_⟩
  filter_upwards [eventually_comap.mp g] with X h j hj hδ
  exact h ⟨(X,j),hj,hδ⟩ rfl
end
end Occupy

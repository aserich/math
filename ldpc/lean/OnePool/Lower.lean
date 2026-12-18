module
public import OnePool.Boundary

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {S Q Y : Type} {k n N : ℕ} {a b c ε δ h : ℝ}
  {tag : Fin k → Y} {A : Sheet Q k n} {D : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k}

variable [Fintype Q] [DecidableEq Y] [Nonempty S] [Nonempty Q]

theorem lower (l : Ready M tag b) (hd : ∀ i, Block (D i) b)
    (ht : SupportsAt M tag D a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, F M D - a - 5*ε ≤ Sockets.density M tag n := by
  obtain ⟨κ,hκ,hf⟩ := attenuation l.sound hd he
  let C := 2*roof k b + |a| + 1
  have hc : 1 ≤ C := le_add_of_nonneg_left
    (add_nonneg (mul_nonneg (by norm_num) l.nn) (abs_nonneg _))
  obtain ⟨h,hh,h1,h2⟩ := thin (show 0 < min ε (κ/2) by positivity) (zero_le_one.trans hc)
  have hk : 2*h < κ := by
    have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*h by positivity)
    linarith [h2.trans (min_le_right _ _)]
  filter_upwards [eventually_positive,ceiling_bounds hh,l.base he,
    l.inserts hh hh he 1] with n hn hw hv hs
  obtain ⟨N,hp,hl,hr⟩ := hw
  have hN : N ≤ n := Nat.cast_le.mp (hr.trans (mul_le_of_le_one_left (by positivity) h1))
  obtain ⟨I,hI⟩ := reserve hN
  let μ : Fin k → Trial Q := fun _ => pureLaw (Selection.Dist.uniform Q)
  have h0 := hv N (mixed D I I) (legal_mix l.ge hd _ _) (inactive D I) μ
  rw [initial,hI] at h0
  have h3 := hf (N/n) (by positivity)
    ((div_le_iff₀ (cast_pos n)).mpr hr |>.trans_lt hk)
  have h4 := sweep l hd ht (hs N hl) I (by rwa [hI]) I (Subset.refl _)
  have h5 := (l.pin_cost (legal_cold I l.ge) N).trans (add_le_add (l.cold_le I) le_rfl)
  have h6 : (N:ℝ)*(2*roof k b-a) ≤ n*ε := by
    calc
      _ ≤ (N:ℝ)*C := mul_le_mul_of_nonneg_left (by unfold C;linarith [neg_le_abs a]) (by positivity)
      _ ≤ (2*h*n)*C := mul_le_mul_of_nonneg_right hr (zero_le_one.trans hc)
      _ = (n:ℝ)*(2*h*C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans (min_le_left _ _)) (by positivity)
  have hi := sizes I
  rw [hI] at hi
  rw [Sockets.density,le_div_iff₀ (cast_pos n)]
  change (F M D - a - 5*ε)*n ≤ totalGain M tag (Sockets.full Q k n)
  rw [eq_sub_of_add_eq hi] at h4
  linarith [mul_le_mul_of_nonneg_left h3 (cast_pos n).le,
    mul_pos (cast_pos N) he]

/-- Every single finite test with a supporting check inequality gives
    a lower bound. No sign hypothesis on the offset a is needed. -/
theorem affine (l : Ready M tag b) (hd : ∀ i, Block (D i) b)
    (ht : SupportsAt M tag D a) (ho : Maximum M (stage Q k 1) c) : F M D - a ≤ c := by
  by_contra! h
  let η := (F M D - a - c)/10
  have hη : 0 < η := by unfold η;linarith
  have hu := le_of_tendsto_of_tendsto tendsto_const_nhds (l.limit ho) (lower l hd ht hη)
  unfold η at hu
  linarith


end
end OnePool

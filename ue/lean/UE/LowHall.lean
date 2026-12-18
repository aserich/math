module
public import UE.Margins

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {R : UE.Dist (Row V k)}

/-- Simultaneous slack for the planted and ordinary graph, uniform over the
near-uniform assignments. The price b is fixed before the graph is drawn. -/
theorem low_hall (W : Rules A M k) (hk : 2 ≤ k) (hc : Safe k c)
    (h0 : 0 ≤ a) (ha : a < c) (ht : 0 < t) :
    ∃ b ∈ Set.Ioo (0:ℝ) 1, ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n →
      ∀ R, Near W δ (V := V) R → (iid R m).E (hall b) ≤ (1-b)*t*n := by
  obtain ⟨s,hs,hs'⟩ := exists_between ha
  let β := s-a
  have hβ : 0 < β := sub_pos.mpr hs
  let p := (Fintype.card A:ℝ)⁻¹*(t/2)^k
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num)
    (show 1-β/2*p < 1 by linarith only [mul_pos (half_pos hβ) hp]))
  let e := (1-b)*t/4
  have he : 0 < e := by unfold e;have := sub_pos.mpr hb';positivity
  obtain ⟨u,hu,hen⟩ := submodel W hk hc (h0.trans hs.le) hs' (half_pos ht) he
  refine ⟨b,⟨(le_max_left ..).trans_lt hb,hb'⟩,u,hu,?_⟩
  filter_upwards [hen, (atRate_law hβ.le).lower (half_lt_self hβ)] with n hn hl
  intro V _ _ _ hv m hm R hR
  let l := atRate β n
  have ht' : ((l+m:ℕ):ℝ) ≤ s*n := by
    rw [Nat.cast_add]
    dsimp [l]
    have hl' : (atRate β n:ℝ) ≤ (s-a)*n := atRate_le hβ.le n
    linarith only [hl',hm]
  obtain ⟨D',hw,hd,hq⟩ := hn hv ht' _ hR
  have hl' : (1-b)*Fintype.card V ≤ l*p := by
    rw [hv]
    have hh : 1-β/2*p < b := (le_max_right ..).trans_lt hb
    linarith only [mul_le_mul_of_nonneg_right hl hp.le,
      mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α := ℝ) n)]
  have he' : (m:ℝ)*e ≤ n*e := mul_le_mul_of_nonneg_right
    (hm.trans (mul_le_of_le_one_left (by positivity) (ha.trans hc.1).le)) he.le
  refine (hw.compare (half_pos ht).le hb'.le hl' hd m).trans ?_
  rw [hv]
  unfold e at *
  linarith only [hq,he']

omit [Nonempty V] in
theorem hall_error (R : UE.Dist (Row V k)) (h : 0 < t)
    (hu : (iid R m).E (hall b) + t ≤ a) :
    chance (iid R m) (fun x => a < hall b x) ≤ √(m:ℝ)/t := by
  have hi := iid_l1 R (m := m) (f := hall b)
    (fun x i u => peak_change _ inside_gain x i u)
  rw [one_pow,mul_one] at hi
  refine le_trans (markov _ (f := fun x => |hall b x - (iid R m).E (hall b)|)
    (fun _ => abs_nonneg _) h ?_) (div_le_div_of_nonneg_right hi h.le)
  intro x hx
  exact le_trans (by linarith only [hu,hx]) (le_abs_self _)

theorem hall_uniform (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {k m : ℕ}, m ≤ n → ∀ (R : UE.Dist (Row V k)) (b : ℝ),
      (iid R m).E (hall b) ≤ t/2*n →
      chance (iid R m) (fun x => t*n < hall b x) ≤ ε := by
  filter_upwards [(sqrt_ratio 1).eventually (gt_mem_nhds (mul_pos he (half_pos ht))),
    eventually_gt_atTop 0] with n hn hn0
  intro V _ _ k m hm R b hu
  refine (hall_error (m := m) (b := b) (a := t*n) R (mul_pos (half_pos ht) (Nat.cast_pos.mpr hn0))
    (by linarith only [hu])).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hl := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn
  rw [one_mul] at hl
  linarith only [hl, Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)]

end
end UE


module
public import UE.Location
public import UE.LowHall

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


/-- The value of the excess variational problem, in units of one row. -/
def excessLimit (k : ℕ) (c : ℝ) : ℝ := sSup (reward k c '' Set.Icc 0 1)

theorem excess_at {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hu : Ceiling k c (reward k c p)) : excessLimit k c = reward k c p := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨p,hp,rfl⟩,by rintro _ ⟨v,hv,rfl⟩; exact sub_le_iff_le_add'.mpr (hu _ hv)⟩

theorem excess_branch (hk : 3 ≤ k) (hy : UpperBranch k y) :
    excessLimit k (density k y) = reward k (density k y) (survival y) :=
  excess_at ⟨(surv hy.pos).1.le,(surv hy.pos).2.le⟩ (envelope_branch hk hy)

theorem excess_flat (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hc : c ≤ density k z) : Ceiling k c 0 ∧ excessLimit k c = 0 := by
  have h : Ceiling k c 0 := fun p hp => by
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hp.1 k)).trans
      ((root_safe (by omega) hz he).2 _ hp)
  have heq : reward k c 0 = 0 := by
    simp [reward,price,zero_pow (show k ≠ 0 by omega)]
  exact ⟨h,(excess_at (p := 0) ⟨le_rfl,zero_le_one⟩ (heq.symm ▸ h)).trans heq⟩

theorem excess_max (hk : 3 ≤ k) (c : ℝ) :
    Ceiling k c (excessLimit k c) ∧ ∃ p ∈ Set.Ico (0:ℝ) 1, excessLimit k c = reward k c p := by
  obtain ⟨z,⟨hz,he⟩,_⟩ := root_exists hk
  rcases le_or_gt c (density k z) with hc|hc
  · obtain ⟨hu,hl⟩ := excess_flat hk hz he hc
    rw [hl]
    exact ⟨hu,0,⟨le_rfl,zero_lt_one⟩,by simp [reward,price,zero_pow (show k ≠ 0 by omega)]⟩
  obtain ⟨y,⟨hy,rfl⟩,_⟩ := upper_exists hk hz he hc
  have hs : UpperBranch k y := UpperBranch.mono ⟨hz,he.ge⟩ hy.le
  rw [excess_branch hk hs]
  exact ⟨envelope_branch hk hs,_,⟨(surv hs.pos).1.le,(surv hs.pos).2⟩,rfl⟩

theorem excess_zero_iff (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) :
    excessLimit k c = 0 ↔ c ≤ density k z := by
  refine ⟨fun h => ?_,fun h => (excess_flat hk hz he h).2⟩
  have hm := (excess_max hk c).1 _ ⟨(surv hz).1.le,(surv hz).2.le⟩
  rw [h,add_zero,← root_touch (by omega : 0 < k) hz he] at hm
  exact le_of_mul_le_mul_right hm (pow_pos (surv hz).1 _)

theorem unique_fraction (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hy : z < y) (hp : p ∈ Set.Icc (0:ℝ) 1) (hne : p ≠ survival y) :
    reward k (density k y) p < excessLimit k (density k y) := by
  have hx : UpperBranch k z := ⟨hz,he.ge⟩
  have h0 : 0 < k := by omega
  have ht := surv_inc hy
  rw [excess_branch hk (hx.mono hy.le)]
  rcases lt_or_gt_of_ne hne with hn|hn
  · have hu := reward_inc hk hx hy.le
    rcases le_total (survival z) p with hb|hb
    · exact hu ⟨hb,hn.le⟩ ⟨ht.le,le_rfl⟩ hn
    refine lt_of_le_of_lt ?_ (hu (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht)
    have h1 := (density_inc hk hx).monotoneOn (le_refl z) hy.le hy.le
    have h2 := mul_nonneg (sub_nonneg.mpr h1)
      (sub_nonneg.mpr (pow_le_pow_left₀ hp.1 hb k))
    unfold reward
    linarith only [h2,root_touch h0 hz he,(root_safe h0 hz he).2 p hp]
  exact reward_dec hk (hx.mono hy.le) ⟨le_rfl,hn.le.trans hp.2⟩ ⟨hn.le,hp.2⟩ hn

theorem density_top (hk : 0 < k) : Tendsto (density k) atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (max u 0 * k)] with y hy hu
  have hp := (surv hy).1
  apply le_trans (le_max_left u 0)
  rw [density,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ hp.le (surv hy).2.le)) (le_max_right _ _)).trans hu


variable {M : ℕ → ℕ}

/-- Uniform quantitative formulation for any converging deterministic row count. -/
theorem excess_mean (hk : 3 ≤ k) (hc : 0 ≤ c) (hm : HasRate M c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : UE.Dist V),
      Flat P n → |volume P k (M n) 0 - excessLimit k c*n| ≤ ε*n := by
  obtain ⟨hu,p,hp,hb⟩ := excess_max hk c
  have ht := half_pos he
  have hq : Ceiling k (c+ε/2) (excessLimit k c+ε/2) := by
    intro x hx
    linarith only [hu x hx,mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2 (n := k)) ht.le]
  obtain ⟨D,hd⟩ := exists_nat_gt (((c+1)*k)/(ε/4))
  have hd' : (0:ℝ) < D := lt_of_le_of_lt (by positivity) hd
  have hk' : (c+1)*((k:ℝ)/D) < ε/4 := by
    rw [← mul_div_assoc,div_lt_iff₀ hd',mul_comm (ε/4)]
    exact (div_lt_iff₀ (by positivity)).mp hd
  filter_upwards [envelope_limit hq (by positivity) ht,hm.upper (by linarith : c < c+ε/2),
    hm.lower (by linarith : c-ε/2 < c),hm.upper (by linarith : c < c+1),
    eventually_gt_atTop 1,(size_top.const_mul_atTop (show 0 < ε/4 by positivity)).eventually
      (eventually_ge_atTop (1+(D:ℝ)))] with n htop hl hr hm' hn hf
  intro V _ _ P hP
  apply abs_le.mpr
  constructor
  · have hL := hall_lower hP hn hp (by omega : 0 < k) (by exact_mod_cast hd' : 0 < D) (M n)
    have h1 := mul_le_mul_of_nonneg_right hr (pow_nonneg hp.1 k)
    have h2 := mul_le_mul_of_nonneg_right hm' (show (0:ℝ) ≤ k/D by positivity)
    rw [hb,reward]
    linarith only [h1,h2,hL,hf,mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right (pow_le_one₀ hp.1 hp.2.le (n := k))
        (show 0 ≤ (ε/2)*n by positivity)]
  linarith only [htop P hP _ hl]

theorem excess_L1 (hk : 3 ≤ k) (hc : 0 ≤ c) (hm : HasRate M c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : UE.Dist V),
      Flat P n → (iid (iid P k) (M n)).E (fun x => |hall 1 x-excessLimit k c*n|) ≤ ε*n := by
  filter_upwards [excess_mean hk hc hm (half_pos he),hm.upper (by linarith : c < c+1),
    (sqrt_ratio (c+1)).eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0]
    with n hb hm' hs hn
  intro V _ _ P hP
  have hv := hb P hP
  have hi := iid_l1 (iid P k) (m := M n) (f := hall 1)
    (fun x i u => peak_change _ inside_gain x i u)
  rw [volume_zero] at hv
  rw [one_pow,mul_one] at hi
  let R := iid (iid P k) (M n)
  have h := R.mono (fun x => abs_sub_le (hall 1 x) (R.E (hall 1)) (excessLimit k c*n))
  rw [R.add,R.const] at h
  have hh := (Real.sqrt_le_sqrt hm').trans ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hs).le
  exact h.trans ((add_le_add (hi.trans hh) hv).trans_eq (by ring))

/-- The probability statement includes rates above one and the critical density. -/
theorem excess_probability (hk : 3 ≤ k) (hc : 0 ≤ c) (hm : HasRate M c)
    (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : UE.Dist V),
      Flat P n → chance (iid (iid P k) (M n))
        (fun x => ε ≤ |hall 1 x/n - excessLimit k c|) ≤ δ := by
  filter_upwards [excess_L1 hk hc hm (mul_pos hd he),eventually_gt_atTop 0] with n hl hn
  intro V _ _ P hu
  have hn' : 0 < (n:ℝ) := by positivity
  refine (markov _ (f := fun x => |hall 1 x-excessLimit k c*n|) (fun _ => abs_nonneg _)
      (mul_pos he hn') ?_).trans ((div_le_iff₀ (mul_pos he hn')).mpr ?_)
  · intro x hx
    rw [div_sub' hn'.ne',mul_comm (n:ℝ),abs_div,abs_of_pos hn'] at hx
    exact (le_div_iff₀ hn').mp hx
  simpa only [mul_assoc] using hl P hu

end
end UE

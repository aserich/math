module
public import UE.Branch

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}
variable {x z : ℝ}

def reward (k : ℕ) (c p : ℝ) := c*p^k-price p

theorem reward_ct (k : ℕ) (c : ℝ) : Continuous (reward k c) :=
  (continuous_const.mul (continuous_id.pow k)).sub price_ct

theorem reward_diff (hk : 0 < k) (hx : 0 < x) (c : ℝ) :
    deriv (reward k c) (survival x) = (c-density k x) * ((k:ℝ)*survival x^(k-1)) := by
  let p := survival x
  have hh := (((hasDerivAt_id' p).fun_pow k).const_mul c).fun_sub (price_diff (surv hx).2)
  change deriv (fun v => c * v^k - price v) p = _
  rw [hh.deriv,show -log (1-p) = x by
    rw [show p = survival x from rfl,survival,sub_sub_cancel,log_exp,neg_neg],
    sub_mul,density,div_mul_cancel₀ _ (mul_ne_zero
      (show (k:ℝ) ≠ 0 from by positivity) (pow_ne_zero _ (surv hx).1.ne'))]
  unfold p
  ring

theorem reward_inc (hk : 3 ≤ k) (hx : UpperBranch k x) (hz : x ≤ z) :
    StrictMonoOn (reward k (density k z)) (Set.Icc (survival x) (survival z)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (reward_ct ..).continuousOn
  intro p hp
  rw [interior_Icc] at hp
  obtain ⟨t,ht,rfl⟩ := param ⟨(surv hx.pos).1.trans hp.1,
    hp.2.trans (surv (hx.pos.trans_le hz)).2⟩
  rw [reward_diff (by omega) ht]
  have hl := (surv_inc.lt_iff_lt.mp hp.1).le
  exact mul_pos (sub_pos.mpr (density_inc hk hx hl hz (surv_inc.lt_iff_lt.mp hp.2)))
    (mul_pos (by exact_mod_cast (show 0 < k by omega)) (pow_pos (surv ht).1 _))

theorem reward_dec (hk : 3 ≤ k) (hz : UpperBranch k z) :
    StrictAntiOn (reward k (density k z)) (Set.Icc (survival z) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (reward_ct ..).continuousOn
  intro p hp
  rw [interior_Icc] at hp
  obtain ⟨t,ht,rfl⟩ := param ⟨(surv hz.pos).1.trans hp.1,hp.2⟩
  rw [reward_diff (by omega) ht]
  have hl := surv_inc.lt_iff_lt.mp hp.1
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (density_inc hk hz le_rfl hl.le hl))
    (mul_pos (by exact_mod_cast (show 0 < k by omega)) (pow_pos (surv ht).1 _))

theorem envelope_branch (hk : 3 ≤ k) (hz : UpperBranch k z) :
    Ceiling k (density k z) (reward k (density k z) (survival z)) := by
  obtain ⟨x,⟨hp,he⟩,_⟩ := root_exists hk
  have hx : UpperBranch k x := ⟨hp,he.ge⟩
  have h0 : 0 < k := by omega
  have hl : x ≤ z := (trunc_inc.le_iff_le hp hz.pos).mp (he.trans_le hz.above)
  have ht := surv_inc.monotone hl
  intro p h
  suffices reward k (density k z) p ≤ reward k (density k z) (survival z) by
    exact sub_le_iff_le_add'.mp this
  rcases le_total (survival z) p with hn|hn
  · exact (reward_dec hk hz).antitoneOn ⟨le_rfl,(surv hz.pos).2.le⟩ ⟨hn,h.2⟩ hn
  have hu := (reward_inc hk hx hl).monotoneOn
  rcases le_total (survival x) p with hb|hb
  · exact hu ⟨hb,hn⟩ ⟨ht,le_rfl⟩ hn
  refine le_trans ?_ (hu (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht)
  have h1 := (density_inc hk hx).monotoneOn (le_refl x) hl hl
  have h2 := mul_nonneg (sub_nonneg.mpr h1)
    (sub_nonneg.mpr (pow_le_pow_left₀ h.1 hb k))
  unfold reward
  linarith only [h2,root_touch h0 hp he,(root_safe h0 hp he).2 p h]

end
end UE


module
public import UE.Gap

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}
variable {x z : ℝ}

theorem volume_lower (h0 : 0 ≤ c) (hk : 0 < k) (hp : p ∈ Set.Ico (0:ℝ) 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : UE.Dist V),
      Flat P n → ∀ j : ℕ, (reward k c p - ε)*n + p*j ≤ volume P k (atRate c n) j := by
  obtain ⟨D,hd⟩ := exists_nat_gt ((c*k)/(ε/2))
  have hd' : (0:ℝ) < D := lt_of_le_of_lt (by positivity) hd
  have hk' : (c*k)/D < ε/2 := by rw [div_lt_iff₀ hd',mul_comm (ε/2)];exact (div_lt_iff₀ (by positivity)).mp hd
  filter_upwards [eventually_gt_atTop 1,(size_top.const_mul_atTop (half_pos he)).eventually
      (eventually_ge_atTop (2+(D:ℝ)))] with n hn hv
  intro V _ _ P hu j
  have ht := (volume_plane hu hn hp hk (by exact_mod_cast hd' : 0 < D) (atRate c n) j).trans
    (sweep_cost P k _ _ (by exact_mod_cast hd'))
  have hb := mul_le_mul_of_nonneg_right (atRate_le h0 n) (show (0:ℝ) ≤ k/D by positivity)
  have hc := mul_le_mul_of_nonneg_right (atRate_ge c n) (pow_nonneg hp.1 k)
  unfold reward
  rw [mul_div_assoc] at hk'
  linarith only [ht,hb,hc,hv,pow_le_one₀ hp.1 hp.2.le (n := k),
    mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg (α := ℝ) n)]

theorem volume_rise (h0 : 0 ≤ c) (hk : 0 < k) (hp : p ∈ Set.Ico (0:ℝ) 1)
    (hw : Ceiling k c (reward k c p)) (ht : 0 < t) (ha : a < p) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : UE.Dist V),
      Flat P n →
        a ≤ volume P k (atRate c n) (atRate t n+1) - volume P k (atRate c n) (atRate t n) := by
  let ε := (p-a)*t/4
  have he : 0 < ε := by unfold ε; exact div_pos (mul_pos (sub_pos.mpr ha) ht) (by norm_num)
  filter_upwards [volume_lower h0 hk hp he,envelope_limit hw h0 he,
    (atRate_law ht.le).lower (show t/2 < t by linarith),
    (atRate_top ht).eventually (eventually_gt_atTop 0)] with n hl hu hδ hn
  intro V _ _ P hv
  have hb := convex_end (volume_dj P k (atRate c n)) 0 (atRate t n)
  rw [zero_add] at hb
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < atRate t n)
  have hc := mul_le_mul_of_nonneg_left hδ (sub_nonneg.mpr ha.le)
  unfold ε at hl hu
  linarith only [hb,hc,hl P hv (atRate t n),hu P hv _ (atRate_le h0 n)]

theorem mean_lead (h0 : 0 ≤ c) (hk : 0 < k) (hp : p ∈ Set.Ico (0:ℝ) 1)
    (hw : Ceiling k c (reward k c p)) (hb : b < 1) (ha : a < p) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ((1-b)*a)*n ≤ meanLead V k (atRate c n) b := by
  obtain ⟨u,hu,hv⟩ := exists_between ha
  let t := (1-b)*(u-a)
  have ht := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hu)
  filter_upwards [volume_rise h0 hk hp hw ht hv] with n hh
  intro V _ _ _ hn
  have hw' : Flat (uniformLaw V) n := hn ▸ flat_unif
  have hs := mul_le_mul_of_nonneg_left (hh _ hw') (mul_nonneg (sub_nonneg.mpr hb.le)
    (Nat.cast_nonneg (α := ℝ) n))
  have hg := lead_slope V k (atRate c n) (atRate t n) b
  rw [hn] at hg
  linarith only [hs,hg,atRate_le ht.le n]

end
end UE


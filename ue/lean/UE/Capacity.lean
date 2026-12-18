module
public import UE.Density

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}

theorem slack_limit (k : ℕ) (a : ℝ) (hd : 0 < δ) :
    Tendsto (fun n => slack n k (atRate (δ^2) n) (atRate δ n) a)
      atTop (𝓝 δ) := by
  have he := atRate_law hd.le
  have hs := atRate_law (sq_nonneg δ)
  have ht := ratio_of_ratios (fun n => √((1+a)*n)) (fun n => atRate (δ^2) n)
    (sqrt_ratio (1+a)) hs (by positivity)
  have hv := ratio_of_ratios (fun n => atRate (δ^2) n) (fun n => atRate δ n) hs he hd.ne'
  have hg := ((ht.add ht).const_mul (k:ℝ)).add hv
  simpa only [slack,add_div,zero_div,zero_add,mul_zero,
    show δ^2/δ = δ from by field_simp] using hg

/-- Upper bound for an arbitrary fixed clause density and any affine ceiling. -/
theorem envelope_limit (hc : Ceiling k c b) (h0 : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : UE.Dist V),
      Flat P n → ∀ m : ℕ, (m:ℝ) ≤ c*n → volume P k m 0 ≤ (b+ε)*n := by
  let δ := ε/2/(1+2*c)
  have hd : 0 < δ := by unfold δ; positivity
  let u := b+ε/2
  have hc' : Ceiling k c u := fun p hp => (hc p hp).trans
    (by unfold u;linarith only [he])
  have hv : 0 < 1-c+u := by
    have hh := hc 1 ⟨zero_le_one,le_rfl⟩
    simp [price] at hh
    unfold u
    linarith
  let a := -log (1-c+u)
  have ha : exp (-a) ≤ 1 - c + u := by rw [show -a = log (1-c+u) from neg_neg _,exp_log hv]
  filter_upwards [(slack_limit k (a+c) hd).eventually (gt_mem_nhds
    (show δ < 2*δ from by linarith)),(atRate_top hd).eventually (eventually_gt_atTop 0),
    (atRate_top (sq_pos_of_pos hd)).eventually (eventually_gt_atTop k)] with n hb hD hh
  intro V _ _ P hu m hm
  refine (hall_upper hu hc' ha (Nat.zero_lt_of_lt hh) hh.le hD hm).trans ?_
  have hsl : slack n k (atRate (δ^2) n) (atRate δ n) (a+c) ≤ 2*δ := le_of_lt hb
  have hε : δ * (1+2*c) = ε/2 := div_mul_cancel₀ _ (by positivity)
  unfold u
  linarith only [atRate_le hd.le n,mul_le_mul_of_nonneg_left hsl (show 0 ≤ c*n by positivity),
    congrArg (· * (n:ℝ)) hε]

/-- Uniform in the ambient type, including vertices outside the support. -/
theorem subcritical (hc : Safe k c) (h0 : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : UE.Dist V),
      Flat P n → ∀ m : ℕ, (m:ℝ) ≤ c*n → volume P k m 0 ≤ ε*n := by
  have h' : Ceiling k c 0 := fun p hp => by simpa using hc.2 p hp
  simpa only [zero_add] using envelope_limit h' h0 he

theorem supercritical (hk : 0 < k) (hp : p ∈ Set.Ico (0:ℝ) 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (P : UE.Dist V),
      Flat P n → ∀ m : ℕ, m ≤ n →
        m*p^k - n * price p - ε*n ≤ volume P k m 0 := by
  obtain ⟨D,hd⟩ := exists_nat_gt ((k:ℝ)/(ε/2))
  have hd' : (0:ℝ) < D := lt_of_le_of_lt (by positivity) hd
  have hk' : (k:ℝ)/D < ε/2 := by rw [div_lt_iff₀ hd',mul_comm];exact (div_lt_iff₀ (by positivity)).mp hd
  filter_upwards [eventually_gt_atTop 1,(size_top.const_mul_atTop (half_pos he)).eventually
      (eventually_ge_atTop (1+(D:ℝ)))] with n hn hv
  intro V _ _ P hu m hm
  refine le_trans ?_ (hall_lower hu hn hp hk (by exact_mod_cast hd') m)
  have ht : (m:ℝ)*((k:ℝ)/D) ≤ n*(ε/2) := mul_le_mul
    (by exact_mod_cast hm) hk'.le (by positivity) (by positivity)
  linarith only [ht,hv]

end
end UE


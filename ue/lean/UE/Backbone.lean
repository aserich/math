module
public import UE.RowGrowth

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


variable {M : ℕ → ℕ}

theorem left_rate (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hy : z < y) (ha : a < survival y ^ k) :
    ∃ b : ℝ, 0 < b ∧ b < density k y ∧
      (density k y-b)*a < excessLimit k (density k y) - excessLimit k b := by
  have hx : UpperBranch k z := ⟨hz,he.ge⟩
  have ht : Continuous (fun t => survival t ^ k) :=
    (continuous_const.sub (continuous_exp.comp continuous_id.neg)).pow k
  obtain ⟨u,⟨hzu,huy⟩,hu⟩ := (((show ∀ᶠ u in 𝓝[<] y, z < u from
    nhdsWithin_le_nhds (lt_mem_nhds hy)).and (show ∀ᶠ u in 𝓝[<] y, u < y from
      self_mem_nhdsWithin)).and
    (ht.continuousWithinAt (s := Set.Iio y) (x := y) |>.eventually (lt_mem_nhds ha))).exists
  have hb := density_inc hk hx hzu.le hy.le huy
  refine ⟨_,density_pos (by omega) (hz.trans hzu), hb, ?_⟩
  rw [excess_branch hk (hx.mono hzu.le),reward]
  have hs := surv (hz.trans hzu)
  have hc := (excess_max hk (density k y)).1 _ ⟨hs.1.le,hs.2.le⟩
  linarith only [hc,mul_lt_mul_of_pos_left (show a < survival u ^ k from hu) (sub_pos.mpr hb)]

theorem fraction_moment (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k m : ℕ) :
    volume (uniformLaw V) k (m+1) 0 - volume (uniformLaw V) k m 0 =
      (draw V k m).E (fun x => fraction x ^ k) := by
  rw [volume_edge]
  simp only [iid_zero,share,block,grant_zero]
  rfl

theorem fraction_moment_lower (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hy : z < y) (hm : HasRate M (density k y)) (ha : a < survival y ^ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → a ≤ (draw V k (M n)).E (fun x => fraction x ^ k) := by
  obtain ⟨b,hb,hb',hs⟩ := left_rate hk hz he hy ha
  let c := density k y
  let r := (excessLimit k c - excessLimit k b - (c-b)*a)/4
  have hr : 0 < r := div_pos (sub_pos.mpr hs) (by norm_num)
  have hdiff : Tendsto (fun n => ((M n:ℝ)/n - (atRate b n:ℝ)/n)*a)
      atTop (𝓝 ((c-b)*a)) :=
    (Tendsto.sub hm (atRate_law hb.le)).mul_const a
  obtain ⟨t,ht,ht'⟩ := exists_between hb'
  filter_upwards [excess_mean hk (hb.trans hb').le hm hr,
    excess_mean hk hb.le (atRate_law hb.le) hr,hm.lower ht',
    hdiff.eventually (gt_mem_nhds (lt_add_of_pos_right _ hr)),eventually_gt_atTop 0]
    with n hl hu hM hd hn
  intro V _ _ _ hv
  have hn' : 0 < (n:ℝ) := by positivity
  have hl' : atRate b n < M n := by
    exact_mod_cast lt_of_le_of_lt (atRate_le hb.le n)
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right ht hn') hM)
  let l := M n - atRate b n
  have heq : atRate b n + l = M n := Nat.add_sub_of_le hl'.le
  have hv' : Flat (uniformLaw V) n := hv ▸ flat_unif
  have hc := convex_end (f := fun m => volume (uniformLaw V) k m 0) (volume_dm (uniformLaw V) k 0) (atRate b n) l
  rw [heq,fraction_moment] at hc
  change ((M n:ℝ)/n - (atRate b n:ℝ)/n)*a < (c-b)*a+r at hd
  rw [← sub_div,div_mul_eq_mul_div,div_lt_iff₀ hn'] at hd
  have hcast : (l:ℝ) = M n - (atRate b n:ℝ) := Nat.cast_sub hl'.le
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hl') : 0 < (l:ℝ))
  rw [hcast]
  rw [hcast] at hc
  have hi := (abs_le.mp (hl _ hv')).1
  have hj := (abs_le.mp (hu _ hv')).2
  have hp := mul_pos hr hn'
  unfold r c at hi hj hp hd
  linarith only [hi,hj,hp,hd,hc]


/-- The expected slope controls the lower tail once the upper tail is small. -/
theorem thin_lower_tail {X : Type} [Fintype X] (P : UE.Dist X) (W : X → ℝ)
    (hw : ∀ x, W x ≤ 1) (ha : b < a) (hd : 0 < δ)
    (hl : a-(a-b)*δ/3 ≤ P.E W)
    (hu : chance P (fun x => a + (a-b)*δ/3 ≤ W x) ≤ (a-b)*δ/3) (ha' : 0 ≤ a) :
    chance P (fun x => W x ≤ b) ≤ δ := by
  let t := (a-b)*δ/3
  have ht : 0 < t := by unfold t; exact div_pos (mul_pos (sub_pos.mpr ha) hd) (by norm_num)
  have hc : P.E (fun x => W x + (a-b)*mask (W x ≤ b)) ≤
      P.E (fun x => a + t + mask (a + t ≤ W x)) := by
    apply Dist.mono
    intro x
    by_cases h : W x ≤ b
    · rw [keep h]
      linarith only [h,ht,mask_nn (a+t ≤ W x)]
    rw [drop h,mul_zero,add_zero]
    by_cases hh : a+t ≤ W x
    · rw [keep hh]; linarith only [hw x,ht,ha']
    exact (le_of_not_ge hh).trans (le_add_of_nonneg_right (mask_nn _))
  rw [P.add,P.left,P.add,P.const] at hc
  change P.E _ + (a-b) * chance P (fun x => W x ≤ b) ≤ a+t+chance P (fun x => a+t ≤ W x) at hc
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  unfold t at hc
  linarith only [hc,hl,hu]

theorem fraction_lower (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate M (density k y)) (ha : a < survival y ^ k) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n →
      chance (draw V k (M n)) (fun x => fraction x ^ k ≤ a) ≤ δ := by
  have ht := div_pos (mul_pos (sub_pos.mpr ha) hd) (show (0:ℝ) < 3 by norm_num)
  filter_upwards [fraction_upper hk hz he hy hm (lt_add_of_pos_right _ ht) ht,
    fraction_moment_lower hk hz he hy hm (sub_lt_self _ ht)] with n hu hl
  intro V _ _ _ hv
  exact thin_lower_tail _ (fun x => fraction x ^ k)
    (fun x => pow_le_one₀ (fraction_mem x).1 (fraction_mem x).2)
    ha hd (hl hv) (hu hv) (pow_nonneg (surv (hz.trans hy)).1.le k)

/-- Lemma 6, also valid for arbitrary sequences at the given density. -/
theorem backbone_limit (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate M (density k y)) (heps : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → chance (draw V k (M n))
        (fun x => ε ≤ |(backbone x).card/(n:ℝ) - survival y|) ≤ δ := by
  have h0 := (surv (hz.trans hy)).1
  have h1 := pow_lt_pow_left₀ (max_lt h0 (sub_lt_self (survival y) heps))
    (le_max_left ..) (by omega : k ≠ 0)
  have h2 := pow_lt_pow_left₀ (lt_add_of_pos_right _ heps) h0.le (by omega : k ≠ 0)
  filter_upwards [fraction_lower hk hz he hy hm h1 (half_pos hd),
    fraction_upper hk hz he hy hm h2 (half_pos hd)] with n hl hu
  intro V _ _ _ hv
  refine le_trans (chance_mono _ ?_) ((chance_pair _ _ _).trans
    ((add_le_add (hl hv) (hu hv)).trans_eq (add_halves δ)))
  intro x hx
  rw [← (show (Fintype.card V:ℝ) = n by exact_mod_cast hv),← fraction_def] at hx
  rcases le_abs.mp hx with hx|hx
  · exact Or.inr (pow_le_pow_left₀ (by positivity) (by linarith) k)
  exact Or.inl (pow_le_pow_left₀ (fraction_mem x).1
    (le_max_of_le_right (by linarith)) k)

/-- Testing the maximizing set at the lower capacity. -/
theorem capacity_test {V : Type} [Fintype V] [DecidableEq V] (x : Table V m k) (b : ℝ) :
    (1-b) * (backbone x).card ≤ hall b x - hall 1 x := by
  have h : grant (debit V b) inside x (backbone x) ≤ hall b x := to_peak _ _
  have hx : hall 1 x = grant (debit V 1) inside x (backbone x) := rfl
  rw [hx]
  rw [grant_apply,debit] at h ⊢
  linarith only [h]

theorem capacity_probability (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate M (density k y)) (hp : p < survival y) (hb : b < 1) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → chance (draw V k (M n))
        (fun x => hall b x - hall 1 x < (1-b)*p*n) ≤ δ := by
  filter_upwards [backbone_limit hk hz he hy hm (sub_pos.mpr hp) hd,
    eventually_gt_atTop 0] with n hl hn
  intro V _ _ _ hv
  refine (chance_mono _ ?_).trans (hl hv)
  intro x hx
  rw [mul_assoc] at hx
  have ht := lt_of_le_of_lt (capacity_test x b) hx
  have ht' := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (lt_of_mul_lt_mul_left ht (by linarith))
  exact le_trans (by linarith only [ht']) (neg_le_abs _)

end
end UE

module
public import OddSpin.Geometric

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Uniform series from the first-order tree evolution -/

open Set
variable {n j k : ℕ} {F : Observable} {T : Shape} {A : Team} {t C : ℝ}
  {ms : List ℝ} {D : ℝ → Observable}

lemma new_card (hs : smallSet n A) : (insert n A).card = A.card+1 :=
  Finset.card_insert_of_notMem (fun hh => (lt_irrefl n) (hs _ hh))

lemma step_cap (h : Good n T) (hs : smallSet n A) (hn : k ≤ n) (hc : 0 ≤ C)
    (hb : ∀ l, k ≤ l → ∀ B, smallSet l B → ∀ U, Good l U →
      |F l B U| ≤ cap j l B.card * C) :
    |step F n A T| ≤ cap (j+1) n A.card * ((j:ℝ)+1) * C := by
  have hnn := cap_pos j (n+1) (A.card+1)
  refine (stepBound h (mul_nonneg hnn hc) ?_ ?_).trans ?_
  · intro i hi
    refine (hb n hn _ (oldSmall hs hi) T h).trans ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2]
    exact mul_le_mul_of_nonneg_right (cap_more j n _) hc
  · intro U hU
    have hh := hb _ (Nat.le_succ_of_le hn) _ (insert_small hs) _ hU
    rwa [new_card hs] at hh
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (cap_succ j n A.card) hc

lemma coef_cap (hb : ∀ l, k ≤ l → ∀ B, smallSet l B → ∀ U, Good l U → |F l B U| ≤ 2^B.card)
    (j : ℕ) (hn : k ≤ n) (hs : smallSet n A) (h : Good n T) :
    |coef F j n A T| ≤ cap j n A.card := by
  induction j generalizing n A T with
  | zero =>
    simpa [cap,coef] using hb n hn A hs T h
  | succ j ih =>
    rw [coef,abs_mul,abs_of_pos (by positivity : 0 < ((j:ℝ)+1)⁻¹),
      inv_mul_le_iff₀ (by positivity),mul_comm]
    simpa using step_cap (F:=coef F j) (j:=j) h hs hn (C:=1) zero_le_one
      (fun l hl B hB U hU => by rw [mul_one]; exact ih hl hB hU)

structure Evolves (ms : List ℝ) (k : ℕ) (D : ℝ → Observable) : Prop where
  known : ∀ t, Known ms (D t)
  bounded : ∀ t ∈ Icc (0:ℝ) (1/2), ∀ l, k ≤ l → ∀ B, smallSet l B →
    ∀ U, Good l U → |D t l B U| ≤ 2^B.card
  diff : ∀ t ∈ Icc (0:ℝ) (1/2), ∀ l, k ≤ l → ∀ B, smallSet l B →
    ∀ U, Good l U → HasDerivAt (fun s => D s l B U) (step (D t) l B U) t

theorem remainder (hd : Evolves ms k D) (j : ℕ)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (hn : k ≤ n) (hs : smallSet n A) (h : Good n T) :
    |D t n A T - partialSum (D 0) j t n A T| ≤ cap j n A.card * t^j := by
  induction j generalizing t n A T with
  | zero => simpa [partialSum,cap] using hd.bounded _ ht _ hn _ hs _ h
  | succ j ih =>
    apply powerBound (f:=fun s => D s n A T - partialSum (D 0) (j+1) s n A T)
      (g:=fun s => step (D s) n A T-step (partialSum (D 0) j s) n A T) ht.1
    · simp [partialSum,Finset.sum_range_succ',coef]
    · intro s hst
      exact (hd.diff s ⟨hst.1,hst.2.trans ht.2⟩ n hn A hs T h).sub
        (partialD (hd.known 0) _ _ hs T)
    intro s hst
    have hs' : s ∈ Icc (0:ℝ) (1/2) := ⟨hst.1,hst.2.trans ht.2⟩
    rw [← step_sub (hd.known s) ((hd.known 0).partialSum j s) hs T]
    exact step_cap h hs hn (pow_nonneg hst.1 j) fun _ hl _ hB _ hU =>
      ih hs' hl hB hU

theorem series (hd : Evolves ms k D) (ht : t ∈ Ico (0:ℝ) (1/8))
    (hn : k ≤ n) (hs : smallSet n A) (h : Good n T) :
    HasSum (fun i => t^i * coef (D 0) i n A T) (D t n A T) := by
  have hu : 8*t < 1 := by linarith [ht.2]
  have hb : 0 ≤ t := ht.1
  have hs' : Summable (fun i => t^i * coef (D 0) i n A T) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity : 0 ≤ 8*t) hu).mul_left
        (2^(n+A.card))) fun i => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hb _),mul_pow (8:ℝ)]
    have hc : |coef (D 0) i n A T| ≤ cap i n A.card := by
      exact coef_cap (k:=k) (hd.bounded _ (by norm_num)) i hn hs h
    nlinarith [mul_le_mul_of_nonneg_right (hc.trans (cap_small i n A.card)) (pow_nonneg hb i)]
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 8*t) hu).const_mul
    (2^(n+A.card))
  rw [mul_zero] at hl
  apply hasSum_iff_tendsto_nat_of_summable_norm hs'.norm |>.2
  have hx := (tendsto_const_nhds (x:=D t n A T)).sub hl
  have hy := (tendsto_const_nhds (x:=D t n A T)).add hl
  rw [sub_zero] at hx
  rw [add_zero] at hy
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hy
  all_goals
    filter_upwards with j
    have h₁ := (remainder hd j (show t ∈ Icc (0:ℝ) (1/2) from
      ⟨hb,by linarith [ht.2]⟩) hn hs h).trans
      (mul_le_mul_of_nonneg_right (cap_small j n A.card) (pow_nonneg hb j))
    rw [mul_assoc,← mul_pow] at h₁
    unfold partialSum at h₁
    linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]


end
end OddSpin.Layer

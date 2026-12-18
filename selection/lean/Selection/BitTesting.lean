module
public import Selection.BitVariance
public import Selection.BitChi

/-! Uniform log-odds control and finite-sample error estimates. -/
@[expose] public section
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

theorem odds_ratio {w v : I → ℝ} (hw : ∀ i, w i ∈ Set.Ioo (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Set.Ioo (0:ℝ) 1) (i : I) (y : I → Bool)
    {b c : Bool} {M : ℝ} (h : coin (w i) b * coin (v i) c ≤ M * (coin (w i) c * coin (v i) b)) :
    bits w (Function.update y i b) * bits v (Function.update y i c) ≤
      M * (bits w (Function.update y i c) * bits v (Function.update y i b)) := by
  let L := fun (s : I → ℝ) => ∏ j ∈ univ.erase i, coin (s j) (y j)
  have he (s : I → ℝ) (a : Bool) :
      bits s (Function.update y i a) = coin (s i) a * L s := by
    unfold bits L
    rw [joint_apply,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hw' : 0 < L w := prod_pos fun j _ => coin_pos (hw j) _
  have hv' : 0 < L v := prod_pos fun j _ => coin_pos (hv j) _
  simp only [he]
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos hw' hv').le]

theorem log_ratio (P Q : Selection.Dist Y) (hp : ∀ y, 0 < P y) (hq : ∀ y, 0 < Q y)
    {a b : Y} {M : ℝ} (hm : 0 < M) (h : P a * Q b ≤ M * (P b * Q a)) :
    llr P Q a - llr P Q b ≤ log M := by
  have ht := log_le_log (mul_pos (hp _) (hq _)) h
  rw [log_mul (hp _).ne' (hq _).ne',log_mul hm.ne' (mul_pos (hp _) (hq _)).ne',
    log_mul (hp _).ne' (hq _).ne'] at ht
  unfold llr; linarith

theorem flip_bound (priorLaw : Selection.Dist X) {w : X → I → ℝ} {a b t M : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (ht' : t ≤ 1/2)
    (ha : 0 < a) (hm : 1 ≤ M) (hma : 2 ≤ M*a) (hmb : 2*b ≤ M)
    (h : ∀ x i, w x i ∈ Set.Icc (t*a) (t*b)) (hu : t*b ≤ 1/2) :
    Osc (llr (mix priorLaw fun x => bits (w x)) (bits fun _ => t)) (log M) := by
  let K := fun x => bits (w x)
  let P := mix priorLaw K
  let Q : Selection.Dist (I → Bool) := bits (fun _ => t)
  have hw (x i) : w x i ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨(mul_pos ht.1 ha).trans_le (h x i).1, ((h x i).2.trans hu).trans_lt (by norm_num)⟩
  have hP (y) : 0 < P y := mix_pos priorLaw (K:=K) (fun x => bits_pos (hw x)) y
  have hQ (y) : 0 < Q y := bits_pos (w:=fun _ => t) (fun _ => ht) y
  have hm' : 0 < M := lt_of_lt_of_le zero_lt_one hm
  intro y i
  have cmp (b c : Bool) (hc : ∀ x, coin (w x i) b * coin t c ≤ M * (coin (w x i) c * coin t b)) :
      llr P Q (Function.update y i b) - llr P Q (Function.update y i c) ≤ log M := by
    apply log_ratio P Q hP hQ hm'
    let Y := fun v => Function.update y i v
    change (priorLaw.E fun x => K x (Y b)) * Q (Y c) ≤ M *
      ((priorLaw.E fun x => K x (Y c)) * Q (Y b))
    rw [← priorLaw.right,← priorLaw.right,← priorLaw.left]
    exact priorLaw.mono fun x => odds_ratio (hw x) (v:=fun _ => t) (fun _ => ht) i y (hc x)
  rw [abs_sub_le_iff]
  constructor
  · apply cmp true false
    intro x
    simp only [coin_apply (Set.Ioo_subset_Icc_self (hw x i)),coin_apply (Set.Ioo_subset_Icc_self ht),
      Bool.false_eq_true,ite_true,ite_false]
    have h' := (h x i).2.trans hu
    have hc : b ≤ M*(1-w x i) := by nlinarith
    nlinarith only [(h x i).2,mul_nonneg (hw x i).1.le ht.1.le,mul_le_mul_of_nonneg_left hc ht.1.le]
  · apply cmp false true
    intro x
    simp only [coin_apply (Set.Ioo_subset_Icc_self (hw x i)),coin_apply (Set.Ioo_subset_Icc_self ht),
      Bool.false_eq_true,ite_true,ite_false]
    have h0 := mul_le_mul_of_nonneg_left (h x i).1 hm'.le
    have hd : 2*t ≤ M*w x i := by nlinarith only [h0,mul_le_mul_of_nonneg_left hma ht.1.le]
    nlinarith only [mul_nonneg (hw x i).1.le ht.1.le,hd,
      mul_le_mul_of_nonneg_left ht' (mul_pos hm' (hw x i).1).le]

def prob (P : Selection.Dist Y) (A : Y → Bool) : ℝ := P.E (fun y => if A y then 1 else 0)

theorem prob_nonneg (P : Selection.Dist Y) (A : Y → Bool) : 0 ≤ prob P A :=
  P.nonneg fun _ => by split <;> simp

theorem prob_compl (P : Selection.Dist Y) (A : Y → Bool) :
    prob P (fun y => !A y) = 1 - prob P A := by
  have h (y) : (if !A y then (1:ℝ) else 0) = 1 - (if A y then 1 else 0) := by
    cases A y <;> norm_num
  rw [prob,funext h,Dist.sub,Dist.const]; rfl

def lrTest (P Q : Selection.Dist Y) (s : ℝ) (y : Y) : Bool := decide (s < llr P Q y)

theorem miss_bound (P Q : Selection.Dist Y) {s r C : ℝ} (hr : 0 < r)
    (hm : s+r ≤ kl P Q) (hc : P.E (fun y => (llr P Q y - kl P Q)^2) ≤ C) :
    prob P (fun y => !lrTest P Q s y) ≤ C / r^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hr),prob,← P.right]
  refine (P.mono ?_).trans hc
  intro y
  by_cases h : s < llr P Q y
  · simp [lrTest,h,sq_nonneg]
  · simp only [lrTest,decide_eq_false h,Bool.not_false,ite_true,one_mul]
    rw [← neg_sq (llr P Q y - kl P Q)]
    exact pow_le_pow_left₀ hr.le (by linarith) 2

theorem false_alarm (P Q : Selection.Dist Y) (hp : ∀ y, 0 < P y) (hq : ∀ y, 0 < Q y)
    (s : ℝ) : prob Q (lrTest P Q s) ≤ Real.exp (-s) := by
  have h (y : Y) : Q y * (if lrTest P Q s y then (1:ℝ) else 0) ≤ Real.exp (-s) * P y := by
    by_cases h : s < llr P Q y
    · simp only [lrTest,decide_eq_true h,ite_true,mul_one]
      rw [← Real.exp_log (hq y),← Real.exp_log (hp y),← Real.exp_add,Real.exp_le_exp]
      unfold llr at h; linarith
    simp [lrTest,h,mul_nonneg (Real.exp_pos _).le (hp y).le]
  refine (sum_le_sum (s:=univ) (fun y _ => h y)).trans_eq ?_
  rw [← mul_sum,P.one,mul_one]


section Sequences
variable {G : ℕ → Type} [∀ n, Fintype (G n)]
   (P Q : ∀ n, Selection.Dist (G n))

def Contiguous : Prop :=
  ∀ A : ∀ n, G n → Bool, Tendsto (fun n => prob (P n) (A n)) atTop (𝓝 0) ↔
    Tendsto (fun n => prob (Q n) (A n)) atTop (𝓝 0)

def Detection : Prop :=
  ∃ A : ∀ n, G n → Bool, Tendsto (fun n => prob (P n) (fun y => !A n y)) atTop (𝓝 0) ∧
    Tendsto (fun n => prob (Q n) (A n)) atTop (𝓝 0)

theorem Contiguous.no_test {P Q : ∀ n, Selection.Dist (G n)}
    (h : Contiguous P Q) : ¬ Detection P Q := by
  rintro ⟨A,hp,hq⟩
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub ((h A).mpr hq)
  simp only [prob_compl] at hp
  exact (one_ne_zero : (1:ℝ) ≠ 0) (by simpa using tendsto_nhds_unique ht hp)

/-- Both errors tend to zero along the original sequence. -/
theorem detection_of_kl {c C : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun n => kl (P n) (Q n) / (n:ℝ)) atTop (𝓝 c))
    (hvar : ∀ᶠ n in atTop, (∀ y, 0 < P n y) ∧ (∀ y, 0 < Q n y) ∧
      (P n).E (fun y => (llr (P n) (Q n) y - kl (P n) (Q n))^2) ≤ C*n) :
    Detection P Q := by
  let A := fun n => lrTest (P n) (Q n) ((n:ℝ)*c/2)
  refine ⟨A,?_,?_⟩
  · have hu : Tendsto (fun n : ℕ => (16*C/c^2) / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => prob_nonneg _ _) ?_
    filter_upwards [hvar,hlim.eventually (lt_mem_nhds (show 3*c/4 < c by linarith)),
      eventually_gt_atTop 0] with n hv hh hn
    have hn' : 0 < (n:ℝ) := by positivity
    have hg : 3*c/4*(n:ℝ) < kl (P n) (Q n) := (lt_div_iff₀ hn').mp hh
    refine (miss_bound (P n) (Q n) (s := n*c/2) (r:=n*c/4) (by positivity)
      (by linarith) hv.2.2).trans_eq ?_
    field_simp
    ring
  · have hu : Tendsto (fun n : ℕ => Real.exp (-((n:ℝ)*c/2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const hc).atTop_div_const (by norm_num)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => prob_nonneg _ _) ?_
    filter_upwards [hvar] with n hv
    exact false_alarm _ _ hv.1 hv.2.1 _
end Sequences


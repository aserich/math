module
public import Bethe.LiftWords
@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {X : Type} [Fintype X]

def rest (n : ℕ) := log n.factorial - ((n:ℝ) * log n - n)

theorem rest_bound (n : ℕ) : rest n ∈ Set.Icc 0 (1+log n) := by
  induction n with
  | zero => norm_num [rest]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; norm_num [rest]
    have hp : 0 < (n:ℝ) := by positivity
    have he : rest (n+1) = rest n + 1 - n * (log (n+1:ℝ) - log n) := by
      unfold rest
      rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)]
      push_cast;ring
    have h1 := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) hp.ne'] at h1
    have hu := mul_le_mul_of_nonneg_right h1 hp.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hu
    have h2 := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [log_div hp.ne' (by positivity)] at h2
    have hl := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ n+1)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at hl
    rw [he,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [hu,hl,ih.1,ih.2]

def massAt (m : ℕ) (n : X → ℕ) (i : X) : ℝ := n i / (m:ℝ)
def ent (p : X → ℝ) := ∑ i, negMulLog (p i)
def gain (p u : X → ℝ) := ∑ i, p i*u i

theorem vol_error {n : X → ℕ} {m : ℕ} (hm : 0 < m) (h : ∑ i, n i = m) :
    |log (vol m n) / m - ent (massAt m n)| ≤
      (1+Fintype.card X:ℝ)*((1+log m)/m) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hs : ∑ i, (n i:ℝ) = (m:ℝ) := by exact_mod_cast h
  have he := congrArg log (vol_exact h)
  rw [log_mul (vol_pos h).ne' (by positivity),Real.log_prod (fun _ _ => by positivity)] at he
  have h1 (i : X) : negMulLog (massAt m n i) * m =
      (n i:ℝ)*log m - n i - log (n i).factorial + rest (n i) := by
    by_cases hz : n i = 0
    · simp [hz,rest,massAt,negMulLog]
    simp only [rest,massAt,negMulLog,log_div (by positivity : (n i:ℝ)≠0) hm'.ne']
    field_simp;ring
  have h2 : ent (massAt m n) * m = m * log m - m - ∑ i, log (n i).factorial + ∑ i, rest (n i) := by
    rw [ent,Finset.sum_mul]
    simp only [h1,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,hs]
  have hl := (rest_bound m).1
  have hu := (rest_bound m).2
  have hn := hl.trans hu
  have h3 : ∑ i, rest (n i) ≤ Fintype.card X * (1+log (m:ℝ)) := by
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    by_cases h0 : n i = 0
    · simpa [h0,rest] using hn
    exact (rest_bound _).2.trans (add_le_add le_rfl (log_le_log (by positivity)
      (by exact_mod_cast (show n i ≤ m by rw [← h];exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)))))
  have h4 := sum_nonneg (s:=univ) (fun i _ => (rest_bound (n i)).1)
  rw [show log (vol m n) / m - ent (massAt m n) =
    (log (vol m n) - ent (massAt m n)*m)/m by rw [sub_div,mul_div_cancel_right₀ _ hm'.ne']]
  rw [← mul_div_assoc,abs_div,abs_of_pos hm',div_le_div_iff_of_pos_right hm',abs_le]
  unfold rest at hl hu
  constructor <;> linarith only [he,h2,h3,h4,hl,hu,hn,
    mul_nonneg (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ _) hn]

theorem vol_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {n : ℕ → X → ℕ}
    (h : ∀ k, ∑ i, n k i = m k) {p : X → ℝ}
    (hp : ∀ i, Tendsto (fun k => massAt (m k) (n k) i) atTop (𝓝 (p i))) :
    Tendsto (fun k => log (vol (m k) (n k)) / (m k:ℝ)) atTop (𝓝 (ent p)) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hm
  have he : Tendsto (fun k => ent (massAt (m k) (n k))) atTop (𝓝 (ent p)) :=
    tendsto_finsetSum _ (fun i _ => (continuous_negMulLog.tendsto _).comp (hp i))
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hu := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn).add hl
  have hf : Tendsto (fun k => (1+(Fintype.card X:ℝ))*((1+log (m k:ℝ))/m k)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,id_eq,add_div,zero_add,mul_zero] using hu.const_mul (1+(Fintype.card X:ℝ))
  have ht : Tendsto (fun k => log (vol (m k) (n k)) / (m k:ℝ) - ent (massAt (m k) (n k)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hf
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with k hk
    rw [Real.norm_eq_abs]; exact vol_error hk (h k)
  simpa using ht.add he

theorem block_limit {m : ℕ → ℕ} {n : ℕ → X → ℕ} {p : X → ℝ}
    (hp : ∀ i, Tendsto (fun k => massAt (m k) (n k) i) atTop (𝓝 (p i))) (u : X → ℝ) :
    Tendsto (fun k => block (n k) u / m k) atTop (𝓝 (gain p u)) := by
  simp only [block,sum_div]
  simp_rw [mul_div_right_comm]
  exact tendsto_finsetSum _ (fun i _ => (hp i).mul_const _)
end
end Bethe.PaletteCount

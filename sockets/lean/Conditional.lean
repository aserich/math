import TypedOutputs
open Selection Sockets Finset Filter Real Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {Y : Type} {n k : ℕ} {tag : Fin k → Y}


theorem conditional {I : Type} [Fintype I] [Nonempty I] {A : Finset I}
    {c : ℝ} (hc : 0 < c) (h : c * Fintype.card I ≤ (A.card : ℝ))
    (f : I → ℝ) :
    c * ((∑ i ∈ A, f i)/A.card - (Selection.Dist.uniform I).E f)^2 ≤
      spread (Selection.Dist.uniform I).E f := by
  let p := Selection.Dist.uniform I
  have ha : 0 < (A.card:ℝ) := lt_of_lt_of_le (by positivity) h
  have hA := card_pos.mp (show 0 < A.card by exact_mod_cast ha)
  have he := (atoms (lottery hA)).jensen (fun x => f x - p.E f)
  rw [Selection.Dist.sub,Selection.Dist.const,lottery_E,lottery_E] at he
  refine (mul_le_mul_of_nonneg_left he hc.le).trans ?_
  rw [← (atoms p).centered]
  unfold p
  rw [Selection.Dist.uniform_E]
  let g := fun i => (f i - (∑ j, f j) / Fintype.card I)^2
  change c * ((∑ i ∈ A, g i)/A.card) ≤ _
  rw [Selection.Dist.uniform_E,← mul_div_assoc,div_le_div_iff₀ ha (by positivity)]
  have hg (i) : 0 ≤ g i := sq_nonneg _
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => hg i)
  calc
    _ = c * Fintype.card I * ∑ i ∈ A, g i := by ring
    _ ≤ A.card * ∑ i, g i := mul_le_mul h hh (sum_nonneg fun i _ => hg i) (by positivity)
    _ = _ := mul_comm _ _

theorem transfer {C c z : ℝ} (hc : 0 < c)
    (A : ∀ n, Finset (Design n tag))
    (ha : ∀ᶠ n in atTop, c * Fintype.card (Design n tag) ≤ ((A n).card : ℝ))
    (f : ∀ n, Design n tag → ℝ) (hf : ∀ n, SwapBound (f n) C)
    (hl : Tendsto (fun n => (wireLaw n tag).E (f n) / n) atTop (𝓝 z)) :
    Tendsto (fun n => ((∑ i ∈ A n, f n i)/(A n).card)/n) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := half_pos he
  filter_upwards [ha,Metric.tendsto_nhds.mp hl _ hp,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop (k*C^2/(c*(ε/2)^2)))] with n hn h1 hn' ht
  have hn0 : 0 < (n:ℝ) := by positivity
  have hb := (conditional hc hn (f n)).trans (hf n).variance
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at hb
  have hx := (div_lt_iff₀ (by positivity : 0 < c*(ε/2)^2)).mp ht
  refine (dist_triangle _ ((wireLaw n tag).E (f n) / n) _).trans_lt
    ((add_lt_add ?_ h1).trans_eq (add_halves ε))
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hn0,div_lt_iff₀ hn0]
  apply lt_of_mul_lt_mul_left _ hc.le
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,sq_abs,mul_pow]
  unfold wireLaw shuffle
  nlinarith only [mul_le_mul_of_nonneg_left hb hc.le,
    mul_lt_mul_of_pos_left hx (mul_pos hc hn0)]

end Codes.Simple

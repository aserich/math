module
public import Incidence.PairLimit
public import Selection.Series

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


def partialSum (x r : ℕ) := ∑ j ∈ range (r+1), (-1:ℝ)^j * (x.choose j)
theorem alternating (x r : ℕ) : partialSum (x+1) r = (-1:ℝ)^r * x.choose r := by
  induction r with
  | zero => simp [partialSum]
  | succ r ih =>
    rw [partialSum,sum_range_succ,← show partialSum (x+1) r = ∑ j ∈ range (r+1), (-1:ℝ)^j * ((x+1).choose j) from rfl,ih,
      Nat.choose_succ_succ,pow_succ]
    push_cast;ring

theorem remainder (x r : ℕ) :
    |(if x = 0 then (1:ℝ) else 0) - partialSum x r| ≤ x.choose r := by
  cases x with
  | zero =>
    have h : partialSum 0 r = 1 := by
      unfold partialSum
      rw [sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
      · simp
    rw [h];simp
  | succ i =>
    simp only [alternating,Nat.succ_ne_zero,↓reduceIte,
      zero_sub,abs_neg,abs_mul,abs_pow,abs_one,one_pow,one_mul,Nat.abs_cast]
    exact_mod_cast Nat.choose_le_choose r (Nat.le_succ i)

variable (tag v w)
def none (n : ℕ) := (wireLaw n tag).E fun e => if (events v w e).card = 0 then 1 else 0
def trunc (r n : ℕ) := ∑ j ∈ range (r+1), (-1:ℝ)^j * total tag v w n j
theorem error (r n : ℕ) : |none tag v w n - trunc tag v w r n| ≤ total tag v w n r := by
  have he : trunc tag v w r n = (wireLaw n tag).E (fun e => partialSum (events v w e).card r) := by
    unfold trunc partialSum
    simp only [factorial, Selection.Dist.sum,Selection.Dist.left]
  rw [he,none,← Selection.Dist.sub,factorial]
  exact ((wireLaw n tag).abs_le _).trans ((wireLaw n tag).mono fun e => remainder _ r)

variable [DecidableEq Y]

theorem limit_sum (r : ℕ) :
    Tendsto (trunc tag v w r) atTop
      (𝓝 (∑ j ∈ range (r+1), (-intensitySum tag v w)^j / (j.factorial:ℝ))) := by
  apply tendsto_finsetSum
  intro i _
  have h := (moment tag v w i).2.const_mul ((-1:ℝ)^i)
  simpa only [← mul_div_assoc, ← mul_pow,neg_one_mul] using h

/-- Inclusion-exclusion with its first omitted term controlled by
a distinct-pair moment, uniformly after fixing the truncation order. -/
theorem poisson :
    Tendsto (none tag v w) atTop (𝓝 (exp (-intensitySum tag v w))) := by
  let a := intensitySum tag v w
  have hs := (exp_series (-a)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht := (exp_series a).summable.tendsto_atTop_zero
  rw [Metric.tendsto_nhds]
  intro ε he
  have hε : 0 < ε/4 := by positivity
  obtain ⟨r,hr,hg⟩ := ((Metric.tendsto_nhds.mp hs _ hε).and
    (ht.eventually (gt_mem_nhds hε))).exists
  have hsmall : a^r / ↑r.factorial < ε/2 := by change _ < ε/4 at hg;linarith
  filter_upwards [Metric.tendsto_nhds.mp (limit_sum tag v w r) _ hε,
    (moment tag v w r).2.eventually (gt_mem_nhds hsmall)] with n hn hb
  have hnm : dist (none tag v w n) (trunc tag v w r n) < ε/2 :=
    by rw [Real.dist_eq];exact (error tag v w r n).trans_lt hb
  exact (dist_triangle _ (trunc tag v w r n) _).trans_lt
    ((add_lt_add hnm ((dist_triangle _ _ _).trans_lt (add_lt_add hn hr))).trans_eq (by ring))
end Codes.Simple.ParallelPairs

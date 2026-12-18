module
public import OnePool.ParityMoments
public import Sockets.Repeated

/-! The kernel for one incoming check, indexed by its excess degree.
All energies in this file are in nats. -/
@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

variable {R : Type} [Fintype R]

def send (j : ℕ) (x : Belief) :=
  message (hard (univ : Finset (Fin (j+1)))) (common _ x) 0

def checkCost (j : ℕ) (x : Belief) := info univ 1 (common j x)
def kernel (j : ℕ) (x p : Belief) := av p (gain (send j x))

theorem send_chan (j : ℕ) (x : Belief) : Chan (send j x) 2 :=
  message_chan (hard_block _).toChan _ _

theorem send_var (j : ℕ) : Varies (send j) := by
  intro A _ a f ha hf
  exact message_var (hard_block (univ : Finset (Fin (j+1)))).toRegular 0
    (a:=fun z => common _ (a z)) (continuous_pi fun _ => ha) hf

theorem send_symm (j : ℕ) (x : Belief) : Invariant complement (send j x) :=
  hard_invariant (mem_univ _) _

theorem cost_series (j : ℕ) (x : Belief) :
    HasSum (fun i => coeff i * moment x i ^ j) (checkCost j x) := by
  unfold checkCost
  simpa only [common,mon,one_pow,mul_one,prod_const,card_univ,Fintype.card_fin] using
    info_series univ (common j x) (by simp : |(1:ℝ)| ≤ 1)

theorem cost_ct (j : ℕ) : Continuous (checkCost j) := by
  have he : checkCost j = fun x => ∑' i, coeff i * moment x i ^ j :=
    funext fun x => (cost_series j x).tsum_eq.symm
  rw [he]
  refine continuous_tsum (fun i => continuous_const.mul ((moment_ct i).pow _)) coeff_sum ?_
  intro i x
  have h := moment_range x i
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (coeff_pos i).le (pow_nonneg h.1 _))]
  exact mul_le_of_le_one_right (coeff_pos i).le (pow_le_one₀ h.1 h.2)

theorem kernel_series (j : ℕ) (x p : Belief) :
    HasSum (fun i => coeff i * moment p i * moment x i ^ j) (kernel j x p) := by
  rw [kernel,send,← replace_one (hard_block _).toChan,hard_info]
  have h := info_series (univ : Finset (Fin (j+1)))
    (Function.update (common _ x) (0 : Fin (j+1)) p) (by simp : |(1:ℝ)| ≤ 1)
  refine h.congr_fun fun i => ?_
  unfold common
  rw [updated_product univ x p i (0:Fin (j+1)),ite_eq_left (mem_univ _)]
  simp [mon,mul_assoc]

theorem checkCost_zero (x : Belief) : checkCost 0 x = log 2 := by
  exact (sub_eq_zero.mp (parity_zero x)).symm

theorem checkCost_range (j : ℕ) (x : Belief) :
    checkCost j x ∈ Set.Icc (0:ℝ) (log 2) := by
  exact ⟨le_of_tendsto_of_tendsto' (hasSum_zero (α:=ℝ) (β:=ℕ))
    (cost_series j x) (fun s => sum_le_sum (fun i _ =>
      mul_nonneg (coeff_pos i).le (pow_nonneg (moment_nn x i) j))),
    (checkCost_zero x) ▸ hasSum_le (fun i =>
      (mul_le_of_le_one_right (coeff_pos i).le (pow_le_one₀ (moment_nn x i)
        (moment_range x i).2)).trans_eq (by simp)) (cost_series j x) (cost_series 0 x)⟩

theorem checkCost_pos {x : Belief} (hx : x ≠ pureLaw fair) (j : ℕ) :
    0 < checkCost j x := by
  rw [← (cost_series j x).tsum_eq]
  exact (cost_series j x).summable.tsum_pos
    (fun i => mul_nonneg (coeff_pos i).le (pow_nonneg (moment_nn x i) j))
    0 (mul_pos (coeff_pos _) (pow_pos (moment_pos hx 0) _))

theorem send_known (j : ℕ) (x : Belief) (p : Bias) :
    known p (send j x) = checkCost j x := by
  rw [send,single_div (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel,
    parityEntropy,sub_sub_cancel]
  rfl

theorem pick_channel {X : Type} (p : Selection.Dist R) {L : R → Rate X} {b : ℝ}
    (hb : 1 ≤ b) (h : ∀ i, Chan (L i) b) : Chan (pick p L) b := by
  constructor
  · have he : pick p L = ∑ i, p i • L i := by
      ext f
      simp only [pick,Selection.Dist.E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact valid_sum _ hb fun j _ => (h j).scale (p.nn j)
  · change p.E (fun j => mass (L j)) = 1
    simp [fun j => (h j).unit,Selection.Dist.const]
  intro c
  simp [pick,fun j => (h j).coord c,Selection.Dist.const]

theorem known_pick (p : Selection.Dist R) (L : R → Rate Bool) (x : Bias) :
    known x (pick p L) = p.E fun i => known x (L i) := by
  simp only [known,pick,Selection.Dist.E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem gain_pick (p : Selection.Dist R) {L : R → Rate Bool} {b : ℝ}
    (h : ∀ i, Chan (L i) b) (x : Belief) :
    av x (gain (pick p L)) = p.E fun i => av x (gain (L i)) :=
  finite_exchange (av_mean x) p (fun y i => gain (L i) y) fun i => (h i).gain_ct

end Codes.Density

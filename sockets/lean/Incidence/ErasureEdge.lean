module
public import Incidence.Corners
public import Incidence.Bias

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC
open Codes.Density Codes.Density.Xor
variable {k d m : ℕ} {u : ℝ} {x : Fin k → ℝ}


abbrev Cube (k : ℕ) := Set.Icc (0:Fin k → ℝ) 1

def pack (hx : x ∈ Cube k) (i : Fin k) : Pr := ⟨x i, hx.1 i,hx.2 i⟩
def profile (hx : x ∈ Cube k) (i : Fin k) : Belief := becLaw (pack hx i)
def success (I : Finset (Fin k)) (x : Fin k → ℝ) := ∏ i ∈ I, (1-x i)

theorem success_mem (I : Finset (Fin k)) (hx : x ∈ Cube k) : success I x ∈ Pr := by
  refine ⟨prod_nonneg fun i _ => sub_nonneg.mpr (hx.2 i),?_⟩
  exact prod_le_one₀ (fun i _ => sub_nonneg.mpr (hx.2 i)) (fun i _ => sub_le_self _ (hx.1 i))

theorem reliability (hx : x ∈ Cube k) (i : Fin k) (n) :
    OnePool.moment (profile hx i) n = 1 - x i := by
  have he : 1 - OnePool.moment (profile hx i) n = x i := bec_moment (pack hx i) n
  linarith

theorem erasure_info (I : Finset (Fin k)) (hx : x ∈ Cube k) :
    info I 1 (profile hx) = log 2 * success I x := by
  have he := info_series I (profile hx) (by simp : |(1:ℝ)| ≤ 1)
  simp only [reliability,mon,one_pow,mul_one] at he
  exact he.unique (Stability.ones.mul_right _)

theorem erasure_bits (I : Finset (Fin k)) (hx : x ∈ Cube k) :
    MET.checkBits I (profile hx) = 1 - success I x := by
  rw [MET.checkBits_eq,erasure_info,div_eq_iff (by positivity)]
  ring

theorem realize {u : ℝ} (h : |u| ≤ 1) : ∃ p : Bias, mag p = u := by
  have hx := abs_le.mp h
  let q : Bias := ⟨fun b => if b then (1-u)/2 else (1+u)/2,
    fun b => by dsimp only; split <;> linarith [hx.1,hx.2],by simp;ring⟩
  use q
  rw [mag_def]
  change (1+u)/2 - (1-u)/2 = _
  ring

theorem incoming_moments (I : Finset (Fin k)) {j : Fin k} (hj : j ∈ I) (μ : MET.State k) (n : ℕ) :
    OnePool.moment (out fair (message (hard I) μ j)) n =
      ∏ i ∈ I.erase j, OnePool.moment (μ i) n := by
  let F (p : Bias) := mon n (mag p)
  have he (z : ℝ) (hz : |z| ≤ 1) :
      OnePool.soft z (fun v => weighted fair F ((fair : Bool → ℝ)*v)) = mon n z := by
    obtain ⟨p,rfl⟩ := realize hz
    rw [OnePool.soft,fair_E,Stability.fair_likelihood,Stability.fair_likelihood]
    simp only [ite_true,Bool.false_eq_true,ite_false,weighted_dist,F,flip_mag]
    rw [mon,mon,pow_mul,neg_sq,pow_mul]
    ring
  rw [OnePool.moment,(message_chan (hard_block _).toChan _ _).out_test fair (mon_ct n),
    message_soft hj,← input_moment]
  exact congrArg (inputs μ) (funext fun p => he _ (prediction_bound _ p))

theorem incoming_law (I : Finset (Fin k)) {j : Fin k} (hj : j ∈ I)
    (hx : x ∈ Cube k) {p : Pr} (hp : p.val = 1 - success (I.erase j) x) :
    out fair (message (hard I) (profile hx) j) = becLaw p := by
  apply moment_ext (symmetric_output (message_chan (hard_block _).toChan _ _)
    (hard_invariant hj _)) (bec_flip p)
  intro n
  rw [incoming_moments _ hj]
  simp_rw [reliability]
  change success _ x = _
  linarith [bec_moment p n]

/-- Probability of at least two unknown inputs. -/
def multiple (I : Finset (Fin k)) (x : Fin k → ℝ) :=
  1 - success I x - ∑ i ∈ I, x i * success (I.erase i) x

theorem checkLoss_eq (I : Finset (Fin k)) (hx : x ∈ Cube k) :
    MET.checkLoss I (profile hx) = multiple I x := by
  have he (i) (hi : i ∈ I) : x i * success (I.erase i) x =
      success (I.erase i) x - success I x := by
    have hu : success I x = (1-x i) * success (I.erase i) x :=
      (mul_prod_erase _ (fun j => 1-x j) hi).symm
    rw [hu];ring
  unfold MET.checkLoss multiple
  rw [sum_congr rfl he]
  simp only [erasure_bits,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring


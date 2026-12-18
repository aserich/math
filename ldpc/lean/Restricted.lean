import Positive
import OnePool.Statement
open Selection Sockets Finset Filter Real Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {Y : Type} {n k : ℕ} {tag : Fin k → Y}


open OnePool
variable {d m : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
def tag0 (k : ℕ) := fun _ : Fin k => ()

def good (n : ℕ) :=
  (simple (tag0 k) v w n).image (equivMatching n (tag0 k)).symm

def restricted (n : ℕ) : Selection.Dist (Matching n k) :=
  if h : (good v w n).Nonempty then lottery h else Selection.Dist.uniform _

theorem size (n : ℕ) : (good v w n).card = (simple (tag0 k) v w n).card :=
  card_image_of_injective _ (equivMatching n (tag0 k)).symm.injective

theorem large :
    ∀ᶠ n in atTop, exp (-4*(k:ℝ)^3) * Fintype.card (Matching n k) ≤
      ((good v w n).card:ℝ) ∧ (good v w n).Nonempty := by
  filter_upwards [eventually_positive (tag0 k) v w] with n hn
  rw [← size,Fintype.card_congr (equivMatching n (tag0 k)).symm] at hn
  have hp : 0 < ((good v w n).card:ℝ) := lt_of_lt_of_le (by positivity) hn
  exact ⟨hn,card_pos.mp (by exact_mod_cast hp)⟩

theorem restriction (n : ℕ) (h : (good v w n).Nonempty) (f : Matching n k → ℝ) :
    (restricted v w n).E f =
      (∑ e ∈ simple (tag0 k) v w n, f e.val)/(simple (tag0 k) v w n).card := by
  rw [restricted,dite_eq_left h,lottery_E,size]
  unfold good
  rw [sum_image (equivMatching n (tag0 k)).symm.injective.injOn]
  rfl

theorem at_zero (f : ∀ n, Matching n k → ℝ) (hf : ∀ n σ, 0 ≤ f n σ)
    (ht : Tendsto (fun n => (Selection.Dist.uniform (Matching n k)).E (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => (restricted v w n).E (f n)) atTop (𝓝 0) := by
  let c := exp (-4*(k:ℝ)^3)
  have hc : 0 < c := exp_pos _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => (Selection.Dist.uniform (Matching n k)).E (f n)/c) atTop (𝓝 0)
      by simpa using ht.div_const c)
  · exact Eventually.of_forall fun n => (atoms _).positive (hf n)
  filter_upwards [large v w] with n h
  rw [restricted,dite_eq_left h.2,lottery_E,Selection.Dist.uniform_E,div_div]
  exact div_le_div₀ (sum_nonneg fun i _ => hf n i)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf n i))
    (by positivity) (by rw [mul_comm];exact h.1)
end Codes.Simple

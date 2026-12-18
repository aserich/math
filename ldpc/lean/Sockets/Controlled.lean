module
public import Sockets.Assay

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [NeZero n] [NeZero k] {V : Wire n k → Rate Q}
variable [Nonempty S] [DecidableEq Y]

def sampledGraph (M : Model S Q k) (A : Sheet Q k n)
    (V : Wire n k → Rate Q) (j l : ℕ) (e : Design n tag) :=
  pinsAt (network M A e) j ⋆ₛ copies (assay M V e) l

def logBudget (k : ℕ) (b : ℝ) :=
  4*(2*roof k b)^2 + (2*roof k b * (k+3))^2 + k*(16*roof k b)^2

theorem logBudget_nn (k : ℕ) (b : ℝ) : 0 ≤ logBudget k b := by
  unfold logBudget
  positivity

theorem count_rate (h : j ≤ n) (ha : 0 ≤ a) : j * (a / n) ≤ a := by
  rw [← mul_div_assoc,div_le_iff₀ (cast_pos n),mul_comm a]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ha

namespace Ready

theorem checked (h : Ready M tag b) (v : Legal A b)
    (s : ∀ i, Block (V i) (roof k b)) (j l : ℕ) (e : Design n tag) :
    Block (sampledGraph M A V j l e) ((netBound k n b * roof k b ^ j) * roof k b ^ l) :=
  ((h.net v e).times (h.pin.repeatN j)).times ((assay_block M s e).repeatN l)

theorem sample_noise (h : Ready M tag b) (v : Legal A b)
    (s : ∀ i, Block (V i) (roof k b)) (hj : j ≤ n) (hl : l ≤ n) (e : Design n tag) :
    Noise (sampledGraph M A V j l e) (n * (4*(2*roof k b)^2)) := by
  let P := disclosure S n
  let T := assay M V e
  have hp := noise_stack (D := fun _ : Fin j => P) h.top fun _ => h.pin
  have ht := noise_stack (D := fun _ : Fin l => T) h.top fun _ => assay_block M s e
  have hh := Noise.times ((h.net v e).times (h.pin.repeatN j))
    ((assay_block M s e).repeatN l)
    (Noise.times (h.net v e) (h.pin.repeatN j) (h.net_noise v e) hp) ht
  intro p
  refine (hh p).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj)
    (sq_nonneg (2*roof k b))
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl)
    (sq_nonneg (2*roof k b))
  linarith

theorem sample_mask (h : Ready M tag b) (v : Legal A b)
    (s : ∀ i, Block (V i) (roof k b)) (hj : j ≤ n) (hl : l ≤ n)
    (e : Design n tag) (z : Fin n) :
    Mask (outside z) (sampledGraph M A V j l e) (2*roof k b * (k+3)) := by
  have hp := (pin_mask (h.labels.trans (roof_ge k h.ge)) z).copies h.pin j
  have ht := (assay_mask M s e z).copies (assay_block M s e) l
  have hh := (h.net_mask v e z).times hp (h.net v e) (h.pin.repeatN j)
  refine (hh.times ht ((h.net v e).times (h.pin.repeatN j))
    ((assay_block M s e).repeatN l)).raise ?_
  have hu : 0 ≤ 2*roof k b := mul_nonneg (by norm_num) (zero_le_one.trans h.top)
  linarith [count_rate hj hu,count_rate hl hu]

theorem sample_swap (h : Ready M tag b) (v : Legal A b)
    (s : ∀ i, Block (V i) (roof k b)) (j : ℕ) (hl : l ≤ n) (p : Dist (Config S n)) :
    SwapBound (fun e : Design n tag => gain (sampledGraph M A V j l e) p) (16*roof k b) := by
  intro e σ x y he
  have hh := (h.net_swap v e σ he).times
    (Change.refl (copies (disclosure S n) j)) (h.net v _) (h.net v _) (h.pin.repeatN j)
  have hc := (assay_swap M s e σ he).copies (assay_block M s _) (assay_block M s _) l
  refine ((hh.times hc ((h.net v _).pin j) ((h.net v _).pin j)
    ((assay_block M s _).repeatN l)).gain (h.checked v s j l _)
      (h.checked v s j l _) p).trans ?_
  have hu : 0 ≤ 8*roof k b := mul_nonneg (by norm_num) (zero_le_one.trans h.top)
  linarith [count_rate hl hu]

theorem sample_variance (h : Ready M tag b) (v : Legal A b)
    (s : ∀ i, Block (V i) (roof k b)) (hj : j ≤ n) (hl : l ≤ n) :
    varCost (wireLaw n tag) (iid M.prior n) (sampledGraph M A V j l) ≤ n * logBudget k b := by
  have hh := shuffle_bound (p := iid M.prior n) (h.checked v s j l)
    (fun e => (h.checked v s j l e).variance (h.sample_noise v s hj hl e)
      (h.sample_mask v s hj hl e) M.prior) (h.sample_swap v s j hl _)
  refine hh.trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,logBudget]
  ring

theorem sample_fluctuation (h : Ready M tag b) (v : Legal A b)
    (s : ∀ i, Block (V i) (roof k b)) (hc : ∀ x ∈ Set.Icc 0 (roof k b), phi x ≤ C)
    (hn : N ≤ n) (hl : l ≤ n) [NeZero N] [NeZero l] :
    grid N (fun j => fluct (wireLaw n tag) (iid M.prior n)
      (fun e => pinsAt (network M A e) j) (assay M V)) ≤
      concentrationError (n*logBudget k b) C N l := by
  refine fluct_grid (wireLaw n tag) (iid M.prior n) (h.net v)
    (assay_block M s) h.pin (assay_below M s) hc N l ?_ ?_
  · intro j hj
    have hh := h.sample_variance v s (hj.le.trans hn) (Nat.zero_le n)
    have hz : (sampledGraph M A V j 0 : Design n tag → Rate (Config S n)) =
        attached (network M A) (disclosure S n) j := by
      funext e
      rw [sampledGraph,copies_zero,together_skip]
      rfl
    rw [hz] at hh
    exact hh
  intro j hj
  exact h.sample_variance v s (hj.le.trans hn) hl

end Ready
end
end Sockets


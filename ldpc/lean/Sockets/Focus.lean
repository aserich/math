module
public import Sockets.Compact

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable [Nonempty S] [NeZero n]

abbrev PairLaw (Q : Type) [Fintype Q] (k : ℕ) := (Fin k → Trial Q) × (Fin k → Trial Q)

def gap (i : Fin k) (R : Rate Q) (w : PairLaw Q k) :=
  |av (w.1 i) (gain R) - av (w.2 i) (gain R)|

def couple (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty) (N : ℕ) :
    Eval (PairLaw Q k) :=
  fun f => grid N fun j => (wireLaw n tag).E fun e =>
    av (lawAt M A e j) fun q => f (population M hA e q,meanLaw M tag hA j)

theorem couple_mean (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (N : ℕ) [NeZero N] : Mean (couple M tag hA N) := by
  let G (j : ℕ) (e : Design n tag) (q : Dist (Config S n)) :=
    (population M hA e q,meanLaw M tag hA j)
  let W (j : ℕ) (e : Design n tag) := push (av (lawAt M A e j)) (G j e)
  have he (j e) : Mean (W j e) :=
    (av_mean _).map ((population_ct M hA e).prodMk continuous_const)
  exact grid_mean_of (U := fun j f => (wireLaw n tag).E fun e => W j e f) N
    fun j => finite_mean _ (U := W j) (he j)

def focus (A : Sheet Q k n) (tag : Fin k → Y) (i : Fin k) (R : Rate Q) (x : Wire n k) :=
  if x.1 ∈ free A then if x.2 ∈ lane tag i then R else skipObs else skipObs

omit [Fintype Q] [Nonempty S] [NeZero n] in
theorem focus_block (h : Block R b) (A : Sheet Q k n) (tag : Fin k → Y) (i : Fin k)
    (x : Wire n k) : Block (focus A tag i R x) (roof k b) := by
  unfold focus
  apply Block.wider _ (roof_ge k h.ge)
  split_ifs <;> first | exact h | exact blank h.ge

def fraction (A : Sheet Q k n) (tag : Fin k → Y) (i : Fin k) :=
  ((free A).card:ℝ) * (lane tag i).card / ((n:ℝ)*k)

omit [Fintype Q] [Nonempty S] [NeZero n] in
theorem fraction_nn (A : Sheet Q k n) (tag : Fin k → Y) (i : Fin k) :
    0 ≤ fraction A tag i := by unfold fraction;positivity

omit [Fintype Q] [Nonempty S] in
theorem fraction_lower (h : δ*n ≤ (free A).card) (tag : Fin k → Y) (i : Fin k) :
    δ / ((k:ℝ)+1) ≤ fraction A tag i := by
  have hk : (0:ℝ) < k := by exact_mod_cast i.pos
  have hc : (1:ℝ) ≤ (lane tag i).card := by exact_mod_cast card_pos.mpr (lane_nonempty tag i)
  by_cases hd : 0 ≤ δ
  · have hh := h.trans (le_mul_of_one_le_right (by positivity) hc)
    refine le_trans ?_ (div_le_div_of_nonneg_right hh (show 0 ≤ (n:ℝ)*k by positivity))
    rw [show (δ*(n:ℝ))/(n*k) = δ/k by field_simp [(cast_pos n).ne']]
    exact div_le_div_of_nonneg_left hd hk (by linarith)
  exact (div_nonpos_of_nonpos_of_nonneg (not_le.mp hd).le (by positivity)).trans
    (fraction_nn A tag i)

variable [NeZero k]

omit [Nonempty S] in
theorem focus_gain (M : Model S Q k) (hA : (free A).Nonempty)
    (h : Block R b) (i : Fin k) (e : Design n tag) (q : Dist (Config S n)) :
    gain (assay M (focus A tag i R) e) q =
      fraction A tag i * av (population M hA e q i) (gain R) := by
  have hn := card_pos.mpr hA
  have hl := card_pos.mpr (lane_nonempty tag i)
  let f (x : Wire n k) := gain R (cell M q (e.val x))
  have he (x : Wire n k) : gain (pull (focus A tag i R x) (wire M (e.val x))) q =
      if x.1 ∈ free A then if x.2 ∈ lane tag i then f x else 0 else 0 := by
    unfold focus
    split_ifs <;> simp only [pull_blank,gain_skip,gain_pull]; rfl
  rw [assay,gain_pick,population_av _ _ _ _ _ h.gain_ct,target_E,Dist.uniform_E,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type]
  have hh (r : Fin n) : (∑ j : Fin k, if r ∈ free A then
      (if j ∈ lane tag i then f (r,j) else 0) else 0) =
      if r ∈ free A then ∑ j ∈ lane tag i, f (r,j) else 0 := by
    by_cases h : r ∈ free A <;> simp [h]
  simp only [he,hh,lottery_E,routes,← sum_div,fraction]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  change ((∑ r ∈ free A, ∑ j ∈ lane tag i, f (r,j)) / _) =
    _ * (((∑ r ∈ free A, ∑ j ∈ lane tag i, f (r,j)) / _) / _)
  field_simp

theorem focus_avg (M : Model S Q k) (hA : (free A).Nonempty)
    (h : Block R b) (i : Fin k) (j : ℕ) (tag : Fin k → Y) :
    meanPrize (wireLaw n tag) (iid M.prior n) (fun e => pinsAt (network M A e) j)
      (assay M (focus A tag i R)) = fraction A tag i * av (meanLaw M tag hA j i) (gain R) := by
  rw [meanLaw_av M tag hA j i h.gain_ct,← Dist.left]
  exact (wireLaw n tag).eq fun e => by simp only [prize,funext (focus_gain M hA h i e),av_left,lawAt]

theorem focus_error (M : Model S Q k) (hA : (free A).Nonempty)
    (h : Block R b) (i : Fin k) (N : ℕ) (tag : Fin k → Y) :
    grid N (fun j => fluct (wireLaw n tag) (iid M.prior n) (fun e => pinsAt (network M A e) j)
      (assay M (focus A tag i R))) = fraction A tag i * couple M tag hA N (gap i R) := by
  rw [couple,← grid_left]
  refine grid_eq fun j _ => ?_
  rw [fluct,innerError,focus_avg M hA h,← Dist.left]
  exact (wireLaw n tag).eq fun e => by
    simp only [adGain,focus_gain M hA h i e,← mul_sub,abs_mul,abs_of_nonneg (fraction_nn _ _ _),
      av_left,gap,lawAt]
end
end Sockets


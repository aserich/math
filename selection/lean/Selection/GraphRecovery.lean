module
public import Selection.GraphDetection

/-! Full-sequence recovery from positive graph divergence and the
class-normalized impossibility criterion below the transition. -/
@[expose] public section
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
open Edges
variable {θ d : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

def bias (p : Selection.Dist (Config Q n)) (e : Pair n) :=
  p.E (pairObs e.val.1 e.val.2)

theorem pairs_le (p : Selection.Dist (Config Q n)) :
    2 * ∑ i, (bias p i)^2 ≤ ∑ i, ∑ j, (p.E (pairObs i j))^2 := by
  have he (i j : Fin n) : pairObs (Q:=Q) i j = pairObs j i := by
    funext x
    simp [pairObs,corr,hits,eq_comm]
  rw [split_sum (fun i j => (p.E (pairObs i j))^2) (fun i j => by rw [he i j])]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

variable [Nonempty Q]

def estimator (Q : Type) := ∀ n : ℕ, Graph n → Config Q n

/-- A single positive advantage for all sufficiently large n. -/
def Recovery (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ d : ℝ) :=
  ∃ (T : estimator Q) (ε : ℝ), 0 < ε ∧
    ∀ᶠ n in atTop, 1 / Fintype.card Q + ε ≤ expected (channel Q θ d n) (T n)

/-- Failure even on a subsequence. -/
def NoRecovery (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ d : ℝ) :=
  ∀ (T : estimator Q) (ε : ℝ), 0 < ε →
    ∀ᶠ n in atTop, expected (channel Q θ d n) (T n) < 1 / Fintype.card Q + ε

theorem graph_chi (h : Parameters Q θ) (hd : 0 < d) (hn : Large Q θ d n) :
    kl (graphLaw Q θ d n) (nullLaw d n) ≤ d/n*θ^2/(1-d/n) *
      ∑ e, (graphLaw Q θ d n).E (fun y => (bias (post (labels Q n) (channel Q θ d n) y) e)^2) := by
  exact chi_bound (labels Q n) (fun e : Pair n => pairObs e.val.1 e.val.2) θ
    (hn.ratio hd) (hn.interior h hd)

theorem advantage (h : Parameters Q θ) (hd : 0 < d) (hn : Large Q θ d n) :
    ∃ T : Graph n → Config Q n,
      kl (graphLaw Q θ d n) (nullLaw d n) / (n:ℝ) ≤
        d * θ^2 * Fintype.card Q * ((Fintype.card Q:ℝ)-1) *
        (expected (channel Q θ d n) T - 1 / Fintype.card Q) := by
  let p := labels Q n
  let K := channel Q θ d n
  let P := graphLaw Q θ d n
  let q := (Fintype.card Q:ℝ)
  let A := ∑ e, P.E (fun y => (bias (post p K y) e)^2)
  obtain ⟨T,ht⟩ := best_labeling p K hn.npos h.q
  refine ⟨T,?_⟩
  let J := expected K T
  have hu : 2*A ≤ (n:ℝ)^2 * (q*(q-1)*J - (q-1)) := by
    have hh := P.mono fun y => pairs_le (post p K y)
    rw [P.left,P.sum univ (fun y e => (bias (post p K y) e)^2)] at hh
    exact hh.trans ht
  have hA : 0 ≤ A := sum_nonneg fun _ _ => P.nonneg fun _ => sq_nonneg _
  have hn' := hn.npos
  have hq : 0 < q := by unfold q; positivity
  have hc : d/n*θ^2/(1-d/n) ≤ 2*(d/n*θ^2) := by
    rw [div_le_iff₀ (sub_pos.mpr (hn.ratio hd).2)]
    nlinarith only [mul_le_mul_of_nonneg_left (hn.half hd)
      (by positivity : 0 ≤ d/(n:ℝ)*θ^2)]
  rw [div_le_iff₀ hn']
  refine (graph_chi h hd hn).trans ((mul_le_mul_of_nonneg_right hc hA).trans ?_)
  calc
    _ = d/n*θ^2 * (2*A) := by ring
    _ ≤ d/n*θ^2 * ((n:ℝ)^2 * (q*(q-1)*J - (q-1))) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = d * θ^2 * q * (q-1) * (J - 1/q) * n := by field_simp

theorem graph_recovery (h : Parameters Q θ) (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (hl : Tendsto (fun n => kl (graphLaw Q θ d n) (nullLaw d n) / (n:ℝ)) atTop (𝓝 c)) :
    Recovery Q θ d := by
  let q := (Fintype.card Q:ℝ)
  let C := d * θ^2 * q * (q-1)
  have hc' : 0 < C := mul_pos
    (mul_pos (mul_pos hd (sq_pos_of_ne_zero h.contrast)) (zero_lt_one.trans h.q)) (sub_pos.mpr h.q)
  have pick (n : ℕ) : ∃ T : Graph n → Config Q n, Large Q θ d n →
      kl (graphLaw Q θ d n) (nullLaw d n)/n ≤ C*(expected (channel Q θ d n) T - 1/q) := by
    by_cases hn : Large Q θ d n
    · obtain ⟨T,ht⟩ := advantage h hd hn
      exact ⟨T,fun _ => ht⟩
    exact ⟨Classical.arbitrary _,fun h' => (hn h').elim⟩
  choose T hT using pick
  refine ⟨T,c/2/C,by positivity,?_⟩
  filter_upwards [large_eventually Q θ d,hl.eventually (lt_mem_nhds (show c/2 < c by linarith))]
    with n hn hv
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hc',mul_comm]
  exact (le_of_lt hv).trans (hT n hn)

/-- Equation (12) in the definition of the external threshold. -/
def mssRecovery (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ d : ℝ) :=
  ∃ (T : estimator Q) (ε : ℝ), 0 < ε ∧ 1 / Fintype.card Q + ε ≤
    limsup (fun n => classExpected (channel Q θ d n) (T n)) atTop

def mssThreshold (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ) :=
  sInf {d : ℝ | 0 < d ∧ mssRecovery Q θ d}

theorem below_recovery (hd : 0 < d) (h : d < mssThreshold Q θ) : NoRecovery Q θ d := by
  intro T ε he
  by_contra hf
  have hv : ∃ᶠ n in atTop, 1 / Fintype.card Q + ε ≤ expected (channel Q θ d n) (T n) := by
    simpa only [Filter.Frequently,not_le] using hf
  have hw : ∃ᶠ n in atTop, 1 / Fintype.card Q + ε/2 ≤
      classExpected (channel Q θ d n) (T n) := by
    have hu := (sampling_error (Fintype.card Q)).eventually
      (gt_mem_nhds (show 0 < ε/2 by positivity))
    refine ((hv.and_eventually hu).and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro n ⟨⟨ha,hb⟩,hn⟩
    have hh := expected_bound (channel Q θ d n) (T n) (by positivity)
    change (Fintype.card Q : ℝ) * √(1/(n:ℝ)) < ε/2 at hb
    linarith
  have hm : mssRecovery Q θ d := ⟨T,ε/2,by positivity,le_limsup_of_frequently_le hw
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => classExpected_le _ _))⟩
  apply h.not_ge
  exact csInf_le ⟨0,fun _ hz => hz.1.le⟩ ⟨hd,hm⟩

theorem zero_degree (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ) :
    NoRecovery Q θ 0 ∧ Contiguous (graphLaw Q θ 0) (nullLaw 0) := by
  have he (n : ℕ) : channel Q θ 0 n = fun _ => nullLaw 0 n := by
    funext x
    unfold channel nullLaw probEdge
    simp
  constructor
  · intro T ε hε
    filter_upwards [eventually_gt_atTop 0, (sampling_error (Fintype.card (Equiv.Perm Q))).eventually
      (gt_mem_nhds hε)] with n hn ht
    rw [he]
    exact (noise_bound _ _ (by positivity)).trans_lt (add_lt_add_right ht _)
  · have hh : graphLaw Q θ 0 = nullLaw 0 := by
      funext n
      apply Selection.Dist.ext_E
      intro f
      rw [graphLaw,he,mix_E,Dist.const]
    rw [hh]
    intro A; rfl


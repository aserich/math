module
public import Selection.GraphPairs
public import Selection.BitClasses
public import Selection.BitTesting

/-! The symmetric sparse stochastic block model. An edge is an unordered pair
of distinct vertices. The probability of that edge is d/n times its weight. -/
@[expose] public section
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
open Edges

abbrev Graph (n : ℕ) := Pair n → Bool

def nullLaw (d : ℝ) (n : ℕ) : Selection.Dist (Graph n) :=
  bits (fun _ => d / n)

structure Parameters (Q : Type) [Fintype Q] (θ : ℝ) : Prop where
  size : 2 ≤ Fintype.card Q
  lo : -1 / ((Fintype.card Q:ℝ)-1) < θ
  hi : θ < 1
  contrast : θ ≠ 0

def withinWeight (Q : Type) [Fintype Q] (θ : ℝ) := 1 + ((Fintype.card Q:ℝ)-1)*θ

def oneEdge (Q : Type) [Fintype Q] (θ : ℝ) :=
  withinWeight Q θ / Fintype.card Q * log (withinWeight Q θ) +
    ((Fintype.card Q:ℝ)-1)*(1-θ) / Fintype.card Q * log (1-θ)

variable {θ d : ℝ} {Q : Type} [Fintype Q] {n : ℕ}

theorem Parameters.q (h : Parameters Q θ) : 1 < (Fintype.card Q:ℝ) := by
  exact_mod_cast h.size

theorem Parameters.pos (h : Parameters Q θ) : 0 < withinWeight Q θ := by
  have hh := (div_lt_iff₀ (sub_pos.mpr h.q)).mp h.lo
  unfold withinWeight; linarith

theorem mss_parameters (h : Parameters Q θ) (hd : 0 < d) :
    let a := d * withinWeight Q θ
    let b := d * (1-θ)
    0 < a ∧ 0 < b ∧ (a+(Fintype.card Q-1:ℝ)*b)/Fintype.card Q = d ∧
      (a-b)/(a+(Fintype.card Q-1:ℝ)*b) = θ := by
  intro a b
  have hq : 0 < (Fintype.card Q:ℝ) := zero_lt_one.trans h.q
  have he : a+((Fintype.card Q:ℝ)-1)*b = d * Fintype.card Q := by
    unfold a b withinWeight; ring
  refine ⟨mul_pos hd h.pos,mul_pos hd (sub_pos.mpr h.hi),?_,?_⟩
  · rw [he,mul_div_cancel_right₀ _ hq.ne']
  rw [he,div_eq_iff (mul_pos hd hq).ne']
  unfold a b withinWeight; ring

variable [DecidableEq Q]

theorem symmetric_value (θ : ℝ) (a b : Q) :
    symmetric Q θ a b = if a = b then withinWeight Q θ else 1-θ := by
  unfold symmetric withinWeight
  split <;> ring

def probEdge (θ d : ℝ) (x : Config Q n) (i : Pair n) :=
  d/n * edge (symmetric Q θ) i x

def channel (Q : Type) [Fintype Q] [DecidableEq Q] (θ d : ℝ) (n : ℕ)
    (x : Config Q n) : Selection.Dist (Graph n) := bits (probEdge θ d x)

def graphLaw (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ d : ℝ) (n : ℕ) :=
  mix (labels Q n) (channel Q θ d n)

def aMin (Q : Type) [Fintype Q] (θ : ℝ) := min (withinWeight Q θ) (1-θ)
def aMax (Q : Type) [Fintype Q] (θ : ℝ) := max 1 (max (withinWeight Q θ) (1-θ))

omit [DecidableEq Q] in
theorem Parameters.minpos (h : Parameters Q θ) : 0 < aMin Q θ :=
  lt_min h.pos (sub_pos.mpr h.hi)

theorem weight_bounds (θ : ℝ) (a b : Q) :
    symmetric Q θ a b ∈ Set.Icc (aMin Q θ) (aMax Q θ) := by
  rw [symmetric_value]
  unfold aMin aMax
  split
  · exact ⟨min_le_left _ _,le_max_of_le_right (le_max_left _ _)⟩
  · exact ⟨min_le_right _ _,le_max_of_le_right (le_max_right _ _)⟩

theorem weight_pos (h : Parameters Q θ) (a b : Q) : 0 < symmetric Q θ a b :=
  h.minpos.trans_le (weight_bounds θ a b).1

structure Large (Q : Type) [Fintype Q] (θ d : ℝ) (n : ℕ) : Prop where
  npos : 0 < (n:ℝ)
  small : d/n * aMax Q θ ≤ 1/2

omit [DecidableEq Q] in
theorem large_eventually (Q : Type) [Fintype Q] (θ d : ℝ) :
    ∀ᶠ n in atTop, Large Q θ d n := by
  have h : Tendsto (fun n : ℕ => d / (n:ℝ) * aMax Q θ) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=d)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (aMax Q θ)
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn ht
  exact ⟨by positivity,le_of_lt ht⟩

omit [DecidableEq Q] in
theorem Large.half (hn : Large Q θ d n) (hd : 0 < d) : d/n ≤ 1/2 :=
  (le_mul_of_one_le_right (div_pos hd hn.npos).le (show 1 ≤ aMax Q θ from le_max_left _ _)).trans hn.small

omit [DecidableEq Q] in
theorem Large.ratio (hn : Large Q θ d n) (hd : 0 < d) : d/n ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨div_pos hd hn.npos,(hn.half hd).trans_lt (by norm_num)⟩

theorem Large.weights (hn : Large Q θ d n) (hd : 0 < d) (x : Config Q n) (i : Pair n) :
    probEdge θ d x i ∈ Set.Icc (d/n * aMin Q θ) (d/n * aMax Q θ) :=
  ⟨mul_le_mul_of_nonneg_left (weight_bounds θ _ _).1 (hn.ratio hd).1.le,
   mul_le_mul_of_nonneg_left (weight_bounds θ _ _).2 (hn.ratio hd).1.le⟩

theorem Large.interior (hn : Large Q θ d n) (h : Parameters Q θ) (hd : 0 < d)
    (x : Config Q n) (i : Pair n) : probEdge θ d x i ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨(mul_pos (hn.ratio hd).1 h.minpos).trans_le (hn.weights hd x i).1,
   ((hn.weights hd x i).2.trans hn.small).trans_lt (by norm_num)⟩

theorem pair_count (n : ℕ) :
    2 * (Fintype.card (Pair n):ℝ) = (n:ℝ)^2 - n := by
  have h := split_sum (n:=n) (fun _ _ => 1) (by intros; rfl)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin] at h
  linarith

variable [Nonempty Q]

theorem edge_mean (f : ℝ → ℝ) (i j : Fin n) (hij : i ≠ j) (θ : ℝ) :
    (labels Q n).E (fun x => f (symmetric Q θ (x i) (x j))) =
      (f (withinWeight Q θ) + ((Fintype.card Q:ℝ)-1)*f (1-θ))/Fintype.card Q := by
  rw [show labels Q n = joint (fun _ : Fin n => Dist.uniform Q) from rfl,condition _ i]
  refine Eq.trans ?_ ((labels Q n).const _)
  apply Selection.Dist.eq
  intro x
  rw [Dist.uniform_E]
  simp only [Function.update_self,Function.update_of_ne (Ne.symm hij),symmetric_value]
  have hid (z : Q) : f (if z = x j then withinWeight Q θ else 1-θ) =
      (if z = x j then f (withinWeight Q θ) - f (1-θ) else 0) + f (1-θ) := by
    split <;> ring
  simp only [hid,sum_add_distrib,Fintype.sum_ite_eq',sum_const,card_univ,nsmul_eq_mul]
  ring

theorem mean_one (θ : ℝ) (i : Pair n) :
    (labels Q n).E (edge (symmetric Q θ) i) = 1 := by
  have h := edge_mean (Q:=Q) (fun x => x) _ _ i.property.ne θ
  refine h.trans ?_
  have hq : 0 < (Fintype.card Q:ℝ) := by positivity
  rw [div_eq_iff hq.ne']
  unfold withinWeight; ring

theorem phi_mean (θ : ℝ) (i j : Fin n) (hij : i ≠ j) :
    (labels Q n).E (fun x => phi (symmetric Q θ (x i) (x j))) = oneEdge Q θ := by
  rw [edge_mean phi i j hij]
  unfold oneEdge phi
  have hq : 0 < (Fintype.card Q:ℝ) := by positivity
  field_simp
  unfold withinWeight; ring


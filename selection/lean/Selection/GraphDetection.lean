module
public import Selection.GraphInformation

/-! Testing by the graph marginal likelihood. -/
@[expose] public section
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
open Edges
variable {θ d : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

theorem incident_bound (j : Fin n) :
    (∑ e : Pair n, (hits e.val.1 j + hits e.val.2 j)) ≤ (n:ℝ) := by
  have hc := split_sum (n:=n) (fun u v => hits u j + hits v j) (fun _ _ => add_comm _ _)
  have he : ∑ i, hits i j = 1 := by simp [hits]
  simp only [sum_add_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc ⊢
  rw [← mul_sum,he] at hc
  linarith

theorem label_change (h : Parameters Q θ) (hd : 0 < d) (hn : Large Q θ d n)
    (x : Config Q n) (j : Fin n) (b : Q) :
    ∑ i, |probEdge θ d x i - probEdge θ d (Function.update x j b) i| ≤ d*aMax Q θ := by
  let c := d/n*aMax Q θ
  have hc : 0 ≤ c := mul_nonneg (hn.ratio hd).1.le (zero_le_one.trans (le_max_left _ _))
  have hi (e : Pair n) :
      |probEdge θ d x e - probEdge θ d (Function.update x j b) e| ≤
        (hits e.val.1 j + hits e.val.2 j)*c := by
    have hu (z) : probEdge θ d z e ≤ c := (hn.weights hd z e).2
    have hv (z) : 0 ≤ probEdge θ d z e := (hn.interior h hd z e).1.le
    have hh : |probEdge θ d x e - probEdge θ d (Function.update x j b) e| ≤ c :=
      abs_sub_le_iff.mpr ⟨(sub_le_self _ (hv _)).trans (hu _),(sub_le_self _ (hv _)).trans (hu _)⟩
    by_cases h1 : e.val.1 = j
    · exact hh.trans (le_mul_of_one_le_left hc (by
        rw [show hits e.val.1 j = 1 by simp [hits,h1]]
        exact le_add_of_nonneg_right (hit_range _ _).1))
    by_cases h2 : e.val.2 = j
    · exact hh.trans (le_mul_of_one_le_left hc (by
        rw [show hits e.val.2 j = 1 by simp [hits,h2]]
        exact le_add_of_nonneg_left (hit_range _ _).1))
    simp [probEdge,edge,h1,h2,hits]
  refine (sum_le_sum (s:=univ) (fun e _ => hi e)).trans ?_
  rw [← sum_mul]
  have hn' := hn.npos
  refine (mul_le_mul_of_nonneg_right (incident_bound j) hc).trans_eq ?_
  unfold c; field_simp

theorem total_edges (_h : Parameters Q θ) (hd : 0 < d) (hn : Large Q θ d n)
    (x : Config Q n) : ∑ i, probEdge θ d x i ≤ n * (d*aMax Q θ) := by
  refine (sum_le_sum (s:=univ) fun i _ => (hn.weights hd x i).2).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hn' := hn.npos
  have hb : 0 < aMax Q θ := zero_lt_one.trans_le (le_max_left _ _)
  have hc : (Fintype.card (Pair n) : ℝ) ≤ (n:ℝ)^2 := by nlinarith [pair_count n]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ d/(n:ℝ)*aMax Q θ)).trans_eq ?_
  field_simp

variable [Nonempty Q]

theorem graph_variance (h : Parameters Q θ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      let P := graphLaw Q θ d n
      let U := nullLaw d n
      (∀ y, 0 < P y) ∧ (∀ y, 0 < U y) ∧
        P.E (fun y => (llr P U y - kl P U)^2) ≤ C*n := by
  let M := max 1 (max (2*aMax Q θ) (2/aMin Q θ))
  have hm : 1 ≤ M := le_max_left _ _
  have hma : 2 ≤ M * aMin Q θ := (div_le_iff₀ h.minpos).mp (le_max_of_le_right (le_max_right _ _))
  have hmb : 2 * aMax Q θ ≤ M := le_max_of_le_right (le_max_left _ _)
  let D := d*aMax Q θ
  refine ⟨D*(log M)^2 + (D*log M)^2,?_⟩
  filter_upwards [large_eventually Q θ d] with n hn
  let P := graphLaw Q θ d n
  let U := nullLaw d n
  refine ⟨mix_pos _ (K:=channel Q θ d n) (fun x => bits_pos (hn.interior h hd x)),
    bits_pos (w:=fun _ => d/n) (fun _ => hn.ratio hd),?_⟩
  have flip : Osc (llr P U) (log M) := flip_bound _ (hn.ratio hd) (hn.half hd) h.minpos hm hma hmb
    (hn.weights hd) hn.small
  refine (efron_stein (Dist.uniform Q) (W:=probEdge θ d)
    (fun x i => Set.Ioo_subset_Icc_self (hn.interior h hd x i))
    (total_edges h hd hn) (label_change h hd hn) (log_nonneg hm) flip).trans_eq ?_
  unfold D; ring

theorem graph_detection (h : Parameters Q θ) (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (hl : Tendsto (fun n => kl (graphLaw Q θ d n) (nullLaw d n) / (n:ℝ)) atTop (𝓝 c)) :
    Detection (graphLaw Q θ d) (nullLaw d) := by
  obtain ⟨C,hC⟩ := graph_variance h hd
  exact detection_of_kl _ _ hc hl hC


module
public import Selection.SymmetricGraph
public import Selection.Convex

/-! Conditional entropy and the divergence chain rule for actual graph laws.
The absent-edge error vanishes after division by the vertex count. -/
@[expose] public section
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
open Edges
variable {θ d : ℝ} {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {n : ℕ}

def information (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ d : ℝ) (n : ℕ) :=
  entropy (labels Q n) - uncertainty (labels Q n) (channel Q θ d n)

def absent (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ t : ℝ) :=
  (labels Q 2).E fun x => phi (1-t*symmetric Q θ (x 0) (x 1))

theorem absent_mean (θ t : ℝ) (e : Pair n) :
    (labels Q n).E (fun x => phi (1-t*edge (symmetric Q θ) e x)) = absent Q θ t := by
  unfold edge absent
  rw [edge_mean (fun u => phi (1-t*u)) _ _ e.property.ne,
    edge_mean (fun u => phi (1-t*u)) (0:Fin 2) 1 (by decide)]

theorem bernoulli_chain (h : Parameters Q θ) (hd : 0 < d) (hn : Large Q θ d n) :
    kl (graphLaw Q θ d n) (nullLaw d n) + information Q θ d n =
    Fintype.card (Pair n) * (d/n * oneEdge Q θ + absent Q θ (d/n) - phi (1-d/n)) := by
  have he := graph_chain (labels Q n) (W:=fun x i => edge (symmetric Q θ) i x)
    (hn.ratio hd) (fun _ _ => weight_pos h _ _) (fun x i => (hn.interior h hd x i).2)
    (mean_one θ) (fun i => phi_mean θ _ _ i.property.ne) (absent_mean θ (d/n))
  exact eq_sub_iff_add_eq.mp he

theorem absent_cost {x : ℝ} (_hx : 0 ≤ x) (hu : x < 1) :
    phi (1-x) ∈ Set.Icc (0:ℝ) (x^2) := by
  have hp := sub_pos.mpr hu
  refine ⟨phi_nn hp.le,?_⟩
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le
  unfold phi
  nlinarith

theorem absent_error (h : Parameters Q θ) (hd : 0 < d) (hn : Large Q θ d n) :
    |absent Q θ (d/n) - phi (1-d/n)| ≤ (d/n * aMax Q θ)^2 := by
  have ha := hn.ratio hd
  have hb : absent Q θ (d/n) ∈ Set.Icc (0:ℝ) ((d/n * aMax Q θ)^2) := by
    refine (labels Q 2).bounds fun x => ?_
    have hp := mul_pos ha.1 (weight_pos h (x 0) (x 1))
    have hu := mul_le_mul_of_nonneg_left (weight_bounds θ (x 0) (x 1)).2 ha.1.le
    have hc := absent_cost hp.le ((hu.trans hn.small).trans_lt (by norm_num))
    exact ⟨hc.1,hc.2.trans (pow_le_pow_left₀ hp.le hu 2)⟩
  have hc := absent_cost ha.1.le ha.2
  have hc' := hc.2.trans (pow_le_pow_left₀ ha.1.le
    (le_mul_of_one_le_right ha.1.le (show 1 ≤ aMax Q θ from le_max_left _ _)) 2)
  exact abs_sub_le_iff.mpr ⟨by linarith [hb.2,hc.1],by linarith [hb.1]⟩

theorem absent_vanishes (h : Parameters Q θ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => n * (absent Q θ (d/n) - phi (1-d/n))) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => (d*aMax Q θ)^2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm' _ hu
  filter_upwards [large_eventually Q θ d] with n hn
  have hn' := hn.npos
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hn']
  refine (mul_le_mul_of_nonneg_left (absent_error h hd hn) hn'.le).trans_eq ?_
  field_simp

theorem conditional_limit (h : Parameters Q θ) (hd : 0 < d) :
    Tendsto (fun n => (kl (graphLaw Q θ d n) (nullLaw d n) + information Q θ d n) / (n:ℝ))
      atTop (𝓝 (d/2*oneEdge Q θ)) := by
  have hu : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (((tendsto_const_nhds (x:=(1:ℝ))).sub hu).mul
    ((tendsto_const_nhds (x:=d*oneEdge Q θ)).add (absent_vanishes h hd))).div_const 2
  rw [show (1-0)*(d*oneEdge Q θ+0)/2 = d/2*oneEdge Q θ by ring] at hl
  refine hl.congr' ?_
  filter_upwards [large_eventually Q θ d] with n hn
  rw [bernoulli_chain h hd hn]
  have hn' := hn.npos
  rw [show (Fintype.card (Pair n):ℝ) = ((n:ℝ)^2-n)/2 by linarith [pair_count n]]
  field_simp
  ring


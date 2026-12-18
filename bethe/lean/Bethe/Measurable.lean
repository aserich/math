module
public import Bethe.Prune

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable {A : Type*} [MeasurableSpace A] {c : ℝ} {x y w : A → ℝ}

theorem meas_site (c : ℝ) {b : A → ℝ} (hb : Measurable b) (hx : Measurable x) :
    Measurable (fun v => site c (b v) (x v)) := by
  unfold site h negMulLog
  fun_prop

def weights := {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ UnitProb p.2.1 ∧ UnitProb p.2.2}

theorem meas_edge {f : ℝ → ℝ → ℝ → ℝ}
    (h : Continuous (fun p : weights => f p.val.1 p.val.2.1 p.val.2.2))
    (mw : Measurable w) (mx : Measurable x) (my : Measurable y)
    (hw : ∀ v, 0 ≤ w v) (hx : ∀ v, UnitProb (x v)) (hy : ∀ v, UnitProb (y v)) :
    Measurable (fun v => f (w v) (x v) (y v)) := by
  let p (v : A) : weights := ⟨(w v,x v,y v),hw v,hx v,hy v⟩
  have hp : Measurable p := (mw.prodMk (mx.prodMk my)).subtype_mk
  exact h.measurable.comp hp

theorem cont_weights {f : ℝ → ℝ → ℝ → ℝ} (h : ∀ {I : Type} {l : Filter I}
    {w x y : ℝ} {W X Y : I → ℝ}, 0 ≤ w → UnitProb x → UnitProb y →
    Tendsto W l (𝓝 w) → Tendsto X l (𝓝 x) → Tendsto Y l (𝓝 y) →
    (∀ᶠ i in l, 0 ≤ W i ∧ UnitProb (X i) ∧ UnitProb (Y i)) →
    Tendsto (fun i => f (W i) (X i) (Y i)) l (𝓝 (f w x y))) :
    Continuous (fun p : weights => f p.val.1 p.val.2.1 p.val.2.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hm := continuous_subtype_val.tendsto p
  exact h p.2.1 p.2.2.1 p.2.2.2 hm.fst_nhds hm.snd_nhds.fst_nhds hm.snd_nhds.snd_nhds (Eventually.of_forall (fun i => i.2))

theorem cont_K (hc : 0 < c) :
    Continuous (fun p : weights => K c p.val.1 p.val.2.1 p.val.2.2) :=
  cont_weights (f:=K c) (fun hw hx hy => tendsto_K hc hw hx hy)

theorem cont_incoming (hc : 0 < c) :
    Continuous (fun p : weights => incoming c p.val.1 p.val.2.1 p.val.2.2) :=
  cont_weights (f:=incoming c) (fun hw hx hy => tendsto_incoming hc hw hx hy)

theorem cont_send (hc : 0 < c) :
    Continuous (fun p : weights => send c p.val.1 p.val.2.1 p.val.2.2) :=
  cont_weights (f:=send c) (fun hw hx hy => tendsto_send hc hw hx hy)

theorem meas_K (hc : 0 < c) (mw : Measurable w) (mx : Measurable x) (my : Measurable y)
    (hw : ∀ v, 0 ≤ w v) (hx : ∀ v, UnitProb (x v)) (hy : ∀ v, UnitProb (y v)) :
    Measurable (fun v => K c (w v) (x v) (y v)) :=
  meas_edge (f:=K c) (cont_K hc) mw mx my hw hx hy

theorem meas_send (hc : 0 < c) (mw : Measurable w) (mx : Measurable x) (my : Measurable y)
    (hw : ∀ v, 0 ≤ w v) (hx : ∀ v, UnitProb (x v)) (hy : ∀ v, UnitProb (y v)) :
    Measurable (fun v => send c (w v) (x v) (y v)) :=
  meas_edge (f:=send c) (cont_send hc) mw mx my hw hx hy

theorem meas_incoming (hc : 0 < c) (mw : Measurable w) (mx : Measurable x) (my : Measurable y)
    (hw : ∀ v, 0 ≤ w v) (hx : ∀ v, UnitProb (x v)) (hy : ∀ v, UnitProb (y v)) :
    Measurable (fun v => incoming c (w v) (x v) (y v)) :=
  meas_edge (f:=incoming c) (cont_incoming hc) mw mx my hw hx hy

theorem site_abs {W b z : ℝ} (hb : 0 ≤ b) (hb' : b ≤ W) (hx : UnitProb z) (c : ℝ) :
    |site c b z| ≤ log 2 + W + |log c| := by
  have h1 : |h z| ≤ log 2 := (abs_of_nonneg (h_nn hx)).trans_le (h_le hx)
  have h2 : |b*z| ≤ W := (abs_of_nonneg (mul_nonneg hb hx.1)).trans_le
    ((mul_le_of_le_one_right hb hx.2).trans hb')
  have h3 : |(1-z)*log c| ≤ |log c| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hx.1)
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

theorem K_abs {w W x y : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (hw' : w ≤ W)
    (hx : Allowed c x) (hy : Allowed c y) : |K c w x y| ≤ W := by
  obtain ⟨h0,h1⟩ := K_bounds hc hw hx hy
  rw [abs_of_nonpos h1]
  linarith only [h0,hw',log_le_sub_one_of_pos (show 0 < 1+w by positivity)]

end
end Bethe

module
public import Bethe.Attainment

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


def cross (T : Tree) (c : ℝ) (x y : T.V → ℝ) (v : T.V) (i : ℕ) :=
  K c (T.w v i) (y v) (x (T.move v i))

def single (T : Tree) (c : ℝ) (x : T.V → ℝ) (v : T.V) (z : ℝ) :=
  site c (T.b v) z + ∑ i ∈ T.ports v, K c (T.w v i) z (x (T.move v i))

def localTotal (T : Tree) (c : ℝ) (x : T.V → ℝ) (v : T.V) (z : ℝ) :=
  T.b v + ∑ i ∈ T.ports v, incoming c (T.w v i) z (x (T.move v i))

theorem Trial.cross_m (hx : T.Trial c x) (hy : T.Trial c y) (hc : 0 < c) (i : ℕ) :
    Measurable fun v => T.cross c x y v i :=
  meas_K hc (T.mw i) hy.meas (hx.meas.comp (T.mm i)) (fun _ => T.hw _ _) (hy.unit hc)
    (fun _ => hx.unit hc _)

theorem Trial.cross_abs (hx : T.Trial c x) (hy : T.Trial c y) (hc : 0 < c) (hW : T.Bounded W)
    (v : T.V) (i : ℕ) (_ : i ∈ T.ports v) : |T.cross c x y v i| ≤ W :=
  K_abs hc (T.hw _ _) (hW.2.2 v i) (hy.ok v) (hx.ok _)

theorem Trial.single_m (hx : T.Trial c x) (hy : T.Trial c y) (hc : 0 < c) :
    Measurable (fun v => T.single c x v (y v)) :=
  hy.vertex_m.add (T.mstar (hx.cross_m hy hc))

theorem Trial.single_int (hx : T.Trial c x) (hy : T.Trial c y) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean) :
    Integrable (fun v => T.single c x v (y v)) T.μ :=
  (hy.vertex_int hc hW).add (T.star_int hf (hx.cross_m hy hc) (hx.cross_abs hy hc hW))

theorem sorted_pair {a b r u w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (ha : UnitProb a)
    (hb : UnitProb b) (hr : UnitProb r) (hu : UnitProb u) :
    K c w b r + K c w a u ≤ K c w (a ⊔ b) (r ⊔ u) + K c w (a ⊓ b) (r ⊓ u) := by
  rcases le_total a b with h|h <;> rcases le_total r u with h'|h'
  · rw [sup_eq_right.mpr h,sup_eq_right.mpr h',inf_eq_left.mpr h,inf_eq_left.mpr h',add_comm,
      add_comm (K c w b u)]
    exact K_monge hc hw ha hr hb hu h h'
  · rw [sup_eq_right.mpr h,sup_eq_left.mpr h',inf_eq_left.mpr h,inf_eq_right.mpr h']
  · rw [sup_eq_left.mpr h,sup_eq_right.mpr h',inf_eq_right.mpr h,inf_eq_left.mpr h',add_comm]
  rw [sup_eq_left.mpr h,sup_eq_left.mpr h',inf_eq_right.mpr h,inf_eq_right.mpr h',add_comm (K c w a r)]
  exact K_monge hc hw hb hu ha hr h h'

theorem Trial.cross_sort (hx : T.Trial c x) (hy : T.Trial c y) (hc : 0 < c) (v : T.V) :
    T.star (T.cross c x y) v + T.star (T.flip (T.cross c x y)) v ≤
    T.star (T.edge c (x ⊔ y)) v + T.star (T.edge c (x ⊓ y)) v := by
  unfold star
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [flip,cross,cross,T.reverse v i hi,T.same v i hi,K_symm hc (T.hw v i) (hy.unit hc (T.move v i)) (hx.unit hc v)]
  exact sorted_pair hc (T.hw v i) (hx.unit hc v) (hy.unit hc v) (hx.unit hc _) (hy.unit hc _)

/-- A one-coordinate deviation, summed over *all* vertices, is controlled
by two admissible simultaneous deviations via sorting and edge reversal. -/
theorem Wins.deviate (h : T.Wins c x) (hy : T.Trial c y) (hc : 0 < c) (hW : T.Bounded W)
    (hf : T.FiniteMean) :
    (∫ v, T.single c x v (y v) ∂T.μ) ≤ ∫ v, T.single c x v (x v) ∂T.μ := by
  have hx := h.1
  have h1 := hx.cross_m hy hc
  have h2 := hx.cross_abs hy hc hW
  have hi := T.star_int hf h1 h2
  have hj := T.star_int hf (T.mflip h1) (fun v i hv => h2 _ _ (T.incidence v i hv))
  have hu := (hx.maximum hy).edge_int hc hW hf
  have hl := (hx.minimum hy).edge_int hc hW hf
  have he := integral_mono (hi.add hj) (hu.add hl) (fun v => hx.cross_sort hy hc v)
  simp only [Pi.add_apply,integral_add hi hj,integral_add hu hl,← T.transport hf _ h1 h2] at he
  have ha := hx.vertex_int hc hW
  have hb := hy.vertex_int hc hW
  have ha' := (hx.maximum hy).vertex_int hc hW
  have hb' := (hx.minimum hy).vertex_int hc hW
  have hv := integral_congr_ae (μ:=T.μ) (Eventually.of_forall (fun v => hx.vertex_max hy v))
  rw [integral_add ha hb,integral_add ha' hb'] at hv
  have h0 := hx.edge_int hc hW hf
  have ha1 := ((hx.maximum hy).le hc hW hf).trans_eq (h.best hc hW hf).symm
  have hb1 := ((hx.minimum hy).le hc hW hf).trans_eq (h.best hc hW hf).symm
  unfold Tree.value utility at ha1 hb1
  rw [integral_add ha' (hu.div_const _),integral_add ha (h0.div_const _),integral_div,integral_div] at ha1
  rw [integral_add hb' (hl.div_const _),integral_add ha (h0.div_const _),integral_div,integral_div] at hb1
  change (∫ v, T.vertex c y v + T.star (T.cross c x y) v ∂T.μ) ≤
    ∫ v, T.vertex c x v + T.star (T.edge c x) v ∂T.μ
  rw [integral_add hb hi,integral_add ha h0]
  linarith only [he,hv,ha1,hb1]

end
end Bethe.Tree

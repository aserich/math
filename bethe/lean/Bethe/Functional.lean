module
public import Bethe.Measurable

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


/-- On a measured tree the state may include any unimodular auxiliary decoration. -/
structure Trial (T : Tree) (c : ℝ) (x : T.V → ℝ) : Prop where
  meas : Measurable x
  ok : ∀ v, Allowed c (x v)

theorem Trial.unit (hx : T.Trial c x) (hc : 0 < c) (v : T.V) : UnitProb (x v) :=
  (hx.ok v).unit hc

theorem Trial.integrable (hx : T.Trial c x) (hc : 0 < c) : Integrable x T.μ :=
  int_bound hx.meas (fun v => (abs_of_nonneg (hx.unit hc v).1).trans_le (hx.ok v).2)

theorem Trial.cut (hx : T.Trial c x) (d : ℕ) : (T.cut d).Trial c x := ⟨hx.meas,hx.ok⟩

theorem Trial.field (hx : T.Trial c x) (ht : 0 ≤ t) : (T.field t ht).Trial c x := ⟨hx.meas,hx.ok⟩

theorem Trial.maximum (hx : T.Trial c x) (hy : T.Trial c y) : T.Trial c (x ⊔ y) :=
  ⟨hx.meas.sup hy.meas,fun v => ⟨(hx.ok v).1.trans (le_sup_left),sup_le (hx.ok v).2 (hy.ok v).2⟩⟩
theorem Trial.minimum (hx : T.Trial c x) (hy : T.Trial c y) : T.Trial c (x ⊓ y) :=
  ⟨hx.meas.inf hy.meas,fun v => ⟨le_inf (hx.ok v).1 (hy.ok v).1,inf_le_left.trans (hx.ok v).2⟩⟩

variable (T)

def vertex (c : ℝ) (x : T.V → ℝ) (v : T.V) := site c (T.b v) (x v)
def edge (c : ℝ) (x : T.V → ℝ) (v : T.V) (i : ℕ) := K c (T.w v i) (x v) (x (T.move v i))
def utility (c : ℝ) (x : T.V → ℝ) (v : T.V) :=
  T.vertex c x v + T.star (T.edge c x) v / 2

/-- Real-valued integral for the finite-mean case and for cutoffs. -/
def value (c : ℝ) (x : T.V → ℝ) := ∫ v, T.utility c x v ∂T.μ
def values (c : ℝ) := {r : ℝ | ∃ x : T.V → ℝ, T.Trial c x ∧ T.value c x = r}
def best (c : ℝ) := sSup (T.values c)

def rootMean (x : T.V → ℝ) := ∫ v, x v ∂T.μ

/-- Lower cuts of the extended value. This retains minus infinity, even
when there is no first moment. -/
def Achieves (c : ℝ) (x : T.V → ℝ) (s : ℝ) := ∀ d, s ≤ (T.cut d).value c x

theorem ones (hc : 0 < c) : T.Trial c (fun _ => 1) :=
  ⟨measurable_const,fun _ => one_allowed hc⟩

theorem value_one (hc : 0 < c) : T.value c (fun _ => 1) = T.rootMean T.b := by
  simp [rootMean,value,utility,vertex,star,edge,K_one hc (T.hw _ _),site,h,negMulLog]

variable {T}

theorem Trial.vertex_m (hx : T.Trial c x) : Measurable (T.vertex c x) :=
  meas_site _ T.mb hx.meas

theorem Trial.edge_m (hx : T.Trial c x) (hc : 0 < c) (i : ℕ) :
    Measurable (fun v => T.edge c x v i) :=
  meas_K hc (T.mw i) hx.meas (hx.meas.comp (T.mm i)) (fun v => T.hw v i)
    (hx.unit hc) (fun _ => hx.unit hc _)

theorem Trial.utility_m (hx : T.Trial c x) (hc : 0 < c) : Measurable (T.utility c x) :=
  hx.vertex_m.add ((T.mstar (hx.edge_m hc)).div_const _)

theorem Trial.vertex_abs (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (v : T.V) :
    |T.vertex c x v| ≤ log 2 + W + |log c| :=
  site_abs (T.hb v) (hW.2.1 v) (hx.unit hc v) c

theorem Trial.edge_abs (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (v : T.V) (i : ℕ) :
    |T.edge c x v i| ≤ W :=
  K_abs hc (T.hw v i) (hW.2.2 v i) (hx.ok _) (hx.ok _)

theorem Trial.edge_le (hx : T.Trial c x) (hc : 0 < c) (v : T.V) (i : ℕ) :
    T.edge c x v i ≤ 0 := (K_bounds hc (T.hw v i) (hx.ok _) (hx.ok _)).2

theorem Trial.vertex_int (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) :
    Integrable (T.vertex c x) T.μ :=
  int_bound hx.vertex_m (hx.vertex_abs hc hW)

theorem Trial.edge_int (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    Integrable (T.star (T.edge c x)) T.μ :=
  T.star_int hf (hx.edge_m hc) (fun v i _ => hx.edge_abs hc hW v i)

theorem Trial.utility_int (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    Integrable (T.utility c x) T.μ :=
  (hx.vertex_int hc hW).add ((hx.edge_int hc hW hf).div_const 2)

theorem Trial.utility_le (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (v : T.V) :
    T.utility c x v ≤ log 2 + W + |log c| :=
  (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (Finset.sum_nonpos fun i _ => hx.edge_le hc v i) (by norm_num : (0:ℝ) ≤ 2))).trans
    ((le_abs_self _).trans (hx.vertex_abs hc hW v))

theorem values_nonempty (T : Tree) (hc : 0 < c) : (T.values c).Nonempty :=
  ⟨_,_,T.ones hc,rfl⟩

theorem value_le (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.value c x ≤ log 2 + W + |log c| := by
  simpa [value] using integral_mono (hx.utility_int hc hW hf)
    (integrable_const (log 2 + W + |log c|)) (hx.utility_le hc hW)

theorem values_bounded (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    BddAbove (T.values c) := by
  refine ⟨log 2+W+|log c|,?_⟩
  rintro _ ⟨x,hx,rfl⟩; exact value_le hx hc hW hf

theorem Trial.le (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.value c x ≤ T.best c :=
  le_csSup (values_bounded hc hW hf) ⟨_,hx,rfl⟩

theorem best_le (hc : 0 < c) (h : ∀ x, T.Trial c x → T.value c x ≤ L) :
    T.best c ≤ L := by
  apply csSup_le (T.values_nonempty hc)
  rintro _ ⟨x,hx,rfl⟩;exact h _ hx

theorem zero_le_best (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    0 ≤ T.best c :=
  (integral_nonneg T.hb).trans ((T.value_one hc).symm.trans_le ((T.ones hc).le hc hW hf))

end
end Bethe.Tree

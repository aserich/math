module
public import Bethe.TwoSides
public import Bethe.RecoverMsg

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

/-- The measured tree with an ordinary root and iid marked branches. -/
abbrev tree : Tree where
  V := B.V
  μ := B.vertices
  ports v := range v.1.1
  move := B.move
  back := B.back
  b v := v.1.2
  w v i := (v.2 i).1.1
  mp := meas_discrete range measurable_fst.fst
  mm := B.mmove
  mr := B.mback
  mb := measurable_subtype_coe.comp measurable_fst.snd
  mw i := measurable_subtype_coe.comp (B.marm i).fst.fst
  hb v := v.1.2.property.1
  hw v i := (v.2 i).1.1.property.1
  incidence v i _ := mem_range.mpr (B.port_lt (v.2 i).2)
  reverse _ _ hi := B.involution (mem_range.mp hi)
  twice v i _ := B.twice v i
  same v i _ := by rw [B.opposite]
  balance := B.balanced

abbrev clock : B.tree.Timing where
  stamp v i := (v.2 i).1.2
  meas i := (B.marm i).fst.snd
  rev v i _ := by
    change (B.move v i |>.2 (B.back v i)).1.2 = _
    rw [B.opposite]

theorem bounded : B.tree.Bounded W :=
  ⟨D.cap,fun v => v.1.2.property.2,fun v i => (v.2 i).1.1.property.2⟩

@[simp] theorem degree (v : B.V) : B.tree.degree v = v.1.1 := card_range _

theorem finite : B.tree.FiniteMean := by
  change Integrable (fun v : B.V => (B.tree.degree v:ℝ)) B.vertices
  simp only [degree]
  exact measurePreserving_fst.integrable_comp_of_integrable D.finite

theorem port_in (h : B.H) (e : Bond W) (g : B.H) :
    B.port h ∈ B.tree.ports (B.attach h e g) := mem_range.mpr (B.port_lt h)

def see (v : B.V) (i : ℕ) : B.Link := (B.own v i, v.2 i)

omit [D.Positive] in
@[fun_prop] theorem msee (i : ℕ) : Measurable fun v => B.see v i :=
  (B.mown i).prodMk (B.marm i)

omit [D.Positive] in
@[simp] theorem see_attach (h : B.H) (e : Bond W) (g : B.H) :
    B.see (B.attach h e g) (B.port h) = (h,e,g) := by simp [see]

theorem to_edges {P : B.V → ℕ → Prop}
    (h : ∀ᵐ v ∂B.vertices, ∀ i ∈ B.tree.ports v, P v i) :
    ∀ᵐ a ∂B.edges, P (B.attach a.1 a.2.1 a.2.2) (B.port a.1) := by
  let S := toMeasurable B.vertices {v | ¬ ∀ i ∈ B.tree.ports v, P v i}
  have hn : B.vertices S = 0 := (measure_toMeasurable _).trans (ae_iff.mp h)
  let f (v : B.V) (_ : ℕ) := if v ∈ S then (1:ℝ≥0∞) else 0
  have hm (i : ℕ) : Measurable (fun v => f v i) :=
    Measurable.ite (measurableSet_toMeasurable _ _) measurable_const measurable_const
  have he : (∫⁻ v, ∑ i ∈ range v.1.1, f v i ∂B.vertices) = 0 := by
    refine (lintegral_eq_zero_iff (B.tree.mstar hm)).mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with v hv
    exact sum_eq_zero fun _ _ => ite_eq_right hv
  rw [B.incidence f hm,mul_eq_zero] at he
  filter_upwards [(lintegral_eq_zero_iff (B.mobserve hm)).mp
    (he.resolve_left (ENNReal.ofReal_pos.mpr D.positive).ne')] with a ha
  by_contra ht
  have ha' : B.attach a.1 a.2.1 a.2.2 ∈ S :=
    subset_toMeasurable _ _ (fun hall => ht (hall _ (B.port_in ..)))
  simp [observe,f,ha'] at ha

theorem to_vertices {P : B.Link → Prop} (h : ∀ᵐ a ∂B.edges, P a) :
    ∀ᵐ v ∂B.vertices, ∀ i ∈ B.tree.ports v, P (B.see v i) := by
  let S := toMeasurable B.edges {a | ¬P a}
  have hn : B.edges S = 0 := (measure_toMeasurable _).trans (ae_iff.mp h)
  let f (v : B.V) (i : ℕ) := if B.see v i ∈ S then (1:ℝ≥0∞) else 0
  have hm (i : ℕ) : Measurable (fun v => f v i) :=
    Measurable.ite ((measurableSet_toMeasurable _ _).preimage (B.msee i))
      measurable_const measurable_const
  have he : ∫⁻ a, B.observe f a ∂B.edges = 0 := by
    refine (lintegral_eq_zero_iff (B.mobserve hm)).mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with a ha
    simp [observe,f,ha]
  have hk := B.incidence f hm
  rw [he,mul_zero] at hk
  filter_upwards [(lintegral_eq_zero_iff (B.tree.mstar hm)).mp hk] with v hv i hi
  by_contra ht
  have ha' : B.see v i ∈ S := subset_toMeasurable _ _ ht
  have hz : f v i ≤ B.tree.star f v := single_le_sum (f:=f v) (fun _ _ => bot_le) hi
  rw [hv] at hz
  simp [f,ha'] at hz

theorem average (f : B.V → ℕ → ℝ) (hf : ∀ i, Measurable (fun v => f v i))
    (h0 : ∀ v, ∀ i ∈ B.tree.ports v, 0 ≤ f v i) :
    (∫ v, B.tree.star f v ∂B.vertices) = D.mean * ∫ a, B.observe f a ∂B.edges := by
  have ho : 0 ≤ᵐ[B.edges] B.observe f :=
    Eventually.of_forall fun a => h0 _ _ (B.port_in a.1 a.2.1 a.2.2)
  rw [B.tree.star_pos f hf h0,integral_eq_lintegral_of_nonneg_ae ho
    (B.mobserve hf).aestronglyMeasurable]
  have h := B.incidence (fun v i => ENNReal.ofReal (f v i)) (fun i => (hf i).ennreal_ofReal)
  exact (congrArg ENNReal.toReal h).trans (by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal D.positive.le]
    rfl)

end
end Bethe.GW.Branch

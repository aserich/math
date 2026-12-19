module
public import OddSpin.ProductIntegral

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-!
## A trial with precisely two independent uniform coordinates

A biased sign can be absorbed into the *same* uniform seed as the
descendant spin. This is a joint, measurable construction for every
root. Below we propagate equality of conditional laws all the way
through the two logarithms of the functional.
-/

abbrev U := ↥unitInterval

structure Mark where
  spin : U → U → ℝ
  measurable : Measurable (Function.uncurry spin)
  bound : ∀ w s, |spin w s| ≤ 1

def Mark.base (Y : Mark) : Base U U where
  outer := volume
  inner := volume
  spin := Y.spin
  meas := Y.measurable
  bound := Y.bound

variable {Ω S Ω' S' : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace Ω'] [MeasurableSpace S']

/-- The trial on the left has no extra random sign. -/
structure Samples (Y : Base Ω' S') (X : Base Ω S) (t : Tilt Ω S) where
  root : Ω' → Ω
  law_root : MeasurePreserving root Y.outer X.outer
  law_leaf : ∀ (w : Ω') (g : ℝ → ℝ), Measurable g →
    (∃ C : ℝ, ∀ x, |x| ≤ 1 → |g x| ≤ C) →
    (∫ y, g (Y.spin w y) ∂Y.inner) =
      ∫ s, mix (t.bias (root w) s)
        (g (X.spin (root w) s)) (g (-X.spin (root w) s)) ∂X.inner

def flipAt (b x : ℝ) (u : U) : ℝ :=
  if u.val ≤ (1+b)/2 then x else -x

lemma flip_bound (b : ℝ) {x : ℝ} (hx : |x| ≤ 1) (u : U) : |flipAt b x u| ≤ 1 := by
  unfold flipAt; split <;> simpa using hx

@[fun_prop] lemma flip_meas {A : Type} [MeasurableSpace A] {u : A → U} {b x : A → ℝ}
    (hb : Measurable b) (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun i => flipAt (b i) (x i) (u i)) := by
  unfold flipAt
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) hx hx.neg

lemma coin {b : ℝ} (hb : |b| ≤ 1) (x : ℝ) (g : ℝ → ℝ) :
    (∫ u : U, g (flipAt b x u)) = mix b (g x) (g (-x)) := by
  let z : U := ⟨(1+b)/2,by constructor <;> linarith [abs_le.mp hb]⟩
  have he (u : U) : g (flipAt b x u) =
      (Iic z).piecewise (fun _ => g x) (fun _ => g (-x)) u := by
    change _ = if u.val ≤ (1+b)/2 then _ else _
    unfold flipAt; split <;> rfl
  simp_rw [he]
  rw [integral_piecewise measurableSet_Iic (integrable_const _).integrableOn
    (integrable_const _).integrableOn,setIntegral_const,setIntegral_const,
    measureReal_compl measurableSet_Iic,probReal_univ, Measure.real_def,
    unitInterval.volume_Iic,ENNReal.toReal_ofReal z.prop.1]
  simp only [smul_eq_mul,z,mix]
  ring

theorem sampleFrom (X : Base Ω U) (t : Tilt Ω U) (hX : X.inner = volume)
    (r : U → Ω) (hr : MeasurePreserving r volume X.outer) :
    ∃ Y : Mark, Nonempty (Samples Y.base X t) := by
  obtain ⟨s,hs,hs'⟩ := ((volume : Measure U).prod (volume : Measure U)).exists_measurable_map_eq
  let spin (w : U) (v : U × U) := flipAt (t.bias (r w) v.1) (X.spin (r w) v.1) v.2
  have hspin {A : Type} [MeasurableSpace A] {w : A → U} {v : A → U × U}
      (hw : Measurable w) (hv : Measurable v) : Measurable (fun i => spin (w i) (v i)) := by
    have hr' := hr.measurable
    unfold spin; fun_prop
  have hb (w v) : |spin w v| ≤ 1 := flip_bound _ (X.bound _ _) _
  let Y : Mark := ⟨fun w u => spin w (s u),hspin measurable_fst (hs.comp measurable_snd),
    fun _ _ => hb _ _⟩
  refine ⟨Y,⟨r,hr,?_⟩⟩
  rintro w g hg ⟨C,hC⟩
  rw [hX]
  let f (v : U × U) := g (spin w v)
  have hm : Measurable f := hg.comp (hspin measurable_const measurable_id)
  have hi : Integrable f ((volume : Measure U).prod (volume : Measure U)) :=
    int_bdd hm (fun v => hC _ (hb w v))
  change (∫ u : U, f (s u)) = _
  rw [←integral_map hs.aemeasurable hm.aestronglyMeasurable, hs',integral_prod f hi]
  apply integral_congr_ae
  filter_upwards with v
  exact coin (t.bound (r w) v) (X.spin (r w) v) g

theorem sample (z : Directing) (t : Tilt Child U) :
    ∃ Y : Mark, Nonempty (Samples Y.base (Tree.generate z) t) := by
  let : MetricSpace Child := TopologicalSpace.metrizableSpaceMetric Child
  let : Nonempty Child := ⟨⟨Measure.dirac (Classical.arbitrary Val), by infer_instance⟩⟩
  obtain ⟨r,hr,hr'⟩ := z.toMeasure.exists_measurable_map_eq
  exact sampleFrom _ _ rfl r ⟨hr,hr'⟩

end
end OddSpin.Literal

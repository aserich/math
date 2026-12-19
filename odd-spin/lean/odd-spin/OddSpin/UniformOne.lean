module
public import OddSpin.UniformBounds

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


variable {Ω S Ω' S' : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace Ω'] [MeasurableSpace S']
  {Y : Base Ω' S'} {X : Base Ω S} {t : Tilt Ω S}
  {n : ℕ}

open Real
variable {a m : ℝ} {Y₀ : Literal.Mark}

lemma cascade_one {A : Type} [Zero A] [MeasurableSpace A] (μ : Measure A)
    {g : (ℕ → A) → ℝ} (hg : ∀ u, 0 < g u) (m : ℝ) :
    cascade [m] μ (fun z => log (g z)) =
    (∫ x, log (∫ y, g (join x (join y 0))^m ∂μ) ∂μ)/m := by
  simp only [cascade,roll,integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.rpow_def_of_pos (hg _),mul_comm]

lemma Samples.edge_sign (R : Samples Y₀.base X t) (h : OneStep.Small a m)
    (p : ℕ) (e : Bool) :
    Literal.bond (Y₀.one ⟨h.interior,h.below⟩) p a (sign e) =
      (∫ w, log (edgePower (group X p) (grouped t p) a m (sign e) w)
        ∂(group X p).outer) / m := by
  unfold Literal.bond
  rw [show (Y₀.one ⟨h.interior,h.below⟩).levels = [m] from rfl,
    cascade_one _ (fun z => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
      (factor_bound h (product_bound _ z) (abs_sign e).le).1)]
  let hb := (R.block p).law_root
  rw [←hb.map_eq, integral_map hb.measurable.aemeasurable
    (edgePower_meas _ _ _ _ _).log.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  exact congrArg log ((R.block p).bond h w e)

lemma Samples.edge (R : Samples Y₀.base X t) (h : OneStep.Small a m)
    (p : ℕ) :
    (Literal.bond (Y₀.one ⟨h.interior,h.below⟩) p a 1 + Literal.bond (Y₀.one ⟨h.interior,h.below⟩) p a (-1))/2 =
      OneStep.edge (group X p) (grouped t p) a m / m := by
  have hi {e : ℝ} (he : |e| ≤ 1) :
      Integrable (fun w => log (edgePower (group X p) (grouped t p) a m e w)) (group X p).outer :=
    int_between (edgePower_meas _ _ _ _ _).log
      (fun w => log_mem (by norm_num : (0:ℝ)<1/2) (edgePower_mem _ _ h he w))
  have h₀ := R.edge_sign h p false
  have h₁ := R.edge_sign h p true
  simp only [sign] at h₀ h₁
  rw [h₀,h₁]
  simp only [OneStep.edge,edgeLog,integral_div,integral_add (hi (by norm_num : |(1:ℝ)| ≤ 1))
    (hi (by norm_num : |(-1:ℝ)| ≤ 1))]
  ring

def spinLog (Y : Base Ω' S') (a m : ℝ) (w : Fin n → Ω') (r : Fin n → Bool) :=
  log (∫ y, valueAt a (inputs Y w r y)^m ∂seeds Y n)

lemma spin_int (Y : Base Ω' S') (h : OneStep.Small a m) (r : Fin n → Bool) :
    Integrable (fun w => spinLog Y a m w r) (Measure.pi (fun _ => Y.outer)) := by
  apply int_between (x:=log (lower n)) (y:=log (upper n))
  · unfold spinLog
    apply Measurable.log;apply meas_int
    unfold valueAt inputs;fun_prop
  · intro w
    apply log_mem (lower_pos n)
    exact int_mem _ (by unfold valueAt inputs;fun_prop) (fun y =>
      power_mem (lower_pos n) (lower_le n) (upper_ge n) h.interior.le h.below.le
        (site_bound h (inputs_bound Y w r y)))

lemma degree_one (Y : Literal.Mark) (h : OneStep.Small a m) (k n : ℕ) :
    degreeValue (Y.one ⟨h.interior,h.below⟩) k a n =
      (∫ w, ∑ r, fair n r * spinLog (group Y.base k) a m w r
        ∂Measure.pi (fun _ => (group Y.base k).outer))/m := by
  unfold degreeValue
  rw [integral_finsetSum _ (fun r _ => (spin_int _ h r).const_mul _), Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold siteAt
  rw [show (Y.one ⟨h.interior,h.below⟩).levels = [m] from rfl,
    cascade_one _ (fun _ => lt_of_lt_of_le (lower_pos n) (site_bound h (fun i => by
      rw [abs_mul,abs_sign,one_mul];exact product_bound _ _)).1),integral_const_mul,
    mul_div_assoc]
  rfl

end
end OddSpin.Literal

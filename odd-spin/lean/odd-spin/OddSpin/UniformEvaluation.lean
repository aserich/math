module
public import OddSpin.UniformOne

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

def signs (g : (Fin n → Bool) → ℝ) := ∑ e, fair n e * g e

lemma fair_push (e : Bool) (x : Fin n → Bool) :
    fair (n+1) (push e x) = 1/2 * fair n x := by
  unfold fair OneStep.weight
  rw [Fin.prod_univ_succ]
  simp

lemma signs_push (g : (Fin (n+1) → Bool) → ℝ) :
    signs g = (signs (fun x => g (push false x)) + signs (fun x => g (push true x)))/2 := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  have he (r : Bool) (e : Fin n → Bool) : E (r,e) = push r e := rfl
  unfold signs
  rw [←E.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool, ←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [he,fair_push]
  ring

lemma Samples.read (R : Samples Y X t) (h : OneStep.Small a m)
    (i j : Ω') (w : Fin n → Ω') :
    signs (spinLog Y a m (push i (push j w))) =
    quenched X t a m (R.root i) (R.root j) (R.root ∘ w) := by
  rw [signs_push,signs_push,signs_push (n:=n) (g:=fun x => spinLog Y a m (push i (push j w))
    (push true x))]
  simp only [signs,spinLog,R.star h]
  simp only [quenched,OneStep.logTerm,avg4,sign]
  ring

lemma Samples.read_degree (R : Samples Y X t) (h : OneStep.Small a m) (n : ℕ) :
    (∫ w, ∑ r, fair n r * spinLog Y a m w r ∂Measure.pi (fun _ => Y.outer)) =
      atDegree X t a m n := by
  match n with
  | 0 =>
    simp [spinLog,valueAt,atDegree]
  | 1 =>
    have he (x : Fin 1 → ℝ) : valueAt a x = 1 := by simp [valueAt]
    simp [spinLog,he,atDegree]
  | n+2 =>
    let F (w : Fin (n+2) → Ω') := ∑ r, fair (n+2) r * spinLog Y a m w r
    have hm : Measurable F := by
      unfold F
      apply Finset.measurable_sum
      intro r _
      apply Measurable.const_mul
      unfold spinLog
      apply Measurable.log;apply meas_int
      unfold valueAt inputs;fun_prop
    have he := (R.law_root.prod R.law_root).prod
      (preserve_vec (fun _ : Fin n => R.law_root))
    have hg : Measurable (localLog X t a m n) := by unfold localLog;fun_prop
    change (∫ w, F w ∂Measure.pi (fun _ => Y.outer)) = _
    rw [atDegree,env,←he.map_eq,integral_map he.measurable.aemeasurable hg.aestronglyMeasurable,
      ←(extend_law Y.outer n).map_eq,
      integral_map (extend_law Y.outer n).measurable.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with w
    exact R.read h w.1.1 w.1.2 w.2

theorem Samples.cost (R : Samples Y₀.base X t) (h : OneStep.Small a m)
    (p : ℕ) (b : ℝ) :
    Literal.J (Y₀.one ⟨h.interior,h.below⟩) p b a = OneStep.J X t p b a m := by
  unfold Literal.J OneStep.J OneStep.site
  rw [R.edge h]
  simp_rw [degree_one Y₀ h,(R.block (p-1)).read_degree h,integral_div]
  ring

end
end OddSpin.Literal

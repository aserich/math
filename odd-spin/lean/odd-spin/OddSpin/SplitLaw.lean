module

public import OddSpin.TwoMarginals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace OddSpin.Replica
noncomputable section

/-!
# Three and four sampled paths

Write (t,s,z) for (t₁₂,t₁₃,t₂₃). A uniform point on the first line
gives (s,z)=(u,min(t,u)). On the second line the missing length below
its first branch is assigned to that branch. This gives
(s,z)=(t,max(t,u)). In sampling the fourth line the only new time used
by the bilinear form is the time r=t₃₄.
-/

abbrev Tr := ℝ × ℝ × ℝ
abbrev Qu := Tr × ℝ

def lineA (p : ℝ × ℝ) : Tr := (p.1,p.2,min p.1 p.2)
def lineB (p : ℝ × ℝ) : Tr := (p.1,p.1,max p.1 p.2)
def atomA (x : Tr) : Qu := (x,x.2.1)
def atomB (x : Tr) : Qu := (x,x.2.2)

@[fun_prop] lemma lineA_meas : Measurable lineA := by unfold lineA; fun_prop
@[fun_prop] lemma lineB_meas : Measurable lineB := by unfold lineB; fun_prop
@[fun_prop] lemma atomA_meas : Measurable atomA := by unfold atomA; fun_prop
@[fun_prop] lemma atomB_meas : Measurable atomB := by unfold atomB; fun_prop

def μ₃ : Measure Tr :=
  (2:ℝ≥0∞)⁻¹ • ((unit.prod unit).map lineA + (unit.prod unit).map lineB)

def μ₄ : Measure Qu :=
  (3:ℝ≥0∞)⁻¹ • (μ₃.prod unit + μ₃.map atomA + μ₃.map atomB)

lemma half_double (μ : Measure ℝ) : (2:ℝ≥0∞)⁻¹ • (μ+μ) = μ := by
  rw [← two_smul ℝ≥0∞ μ,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_smul]

lemma third_triple (μ : Measure ℝ) : (3:ℝ≥0∞)⁻¹ • (μ+μ+μ) = μ := by
  have h : μ+μ+μ = (3:ℝ≥0∞) • μ := by
    rw [show (3:ℝ≥0∞) = 2+1 by norm_num, add_smul, one_smul, two_smul]
  rw [h,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_smul]

private lemma map3 {f : Tr → ℝ} (hf : Measurable f) :
    μ₃.map f = (2:ℝ≥0∞)⁻¹ •
    ((unit.prod unit).map (f ∘ lineA) + (unit.prod unit).map (f ∘ lineB)) := by
  rw [μ₃,Measure.map_smul _ hf.aemeasurable,Measure.map_add _ _ hf,
    Measure.map_map hf lineA_meas,Measure.map_map hf lineB_meas]

lemma t_pres : MeasurePreserving Prod.fst μ₃ unit := by
  refine ⟨measurable_fst,?_⟩
  rw [map3 measurable_fst]
  change (2:ℝ≥0∞)⁻¹ • ((unit.prod unit).map Prod.fst + (unit.prod unit).map Prod.fst) = unit
  rw [half_double, measurePreserving_fst.map_eq]

instance prob3 : IsProbabilityMeasure μ₃ := by
  constructor
  have h := congrArg (fun m : Measure ℝ => m univ) t_pres.map_eq
  simpa [Measure.map_apply measurable_fst] using h

lemma s_pres : MeasurePreserving (fun p : Tr => p.2.1) μ₃ unit := by
  have h : Measurable (fun p : Tr => p.2.1) := by fun_prop
  refine ⟨h,?_⟩
  rw [map3 h]
  change (2:ℝ≥0∞)⁻¹ • ((unit.prod unit).map Prod.snd + (unit.prod unit).map Prod.fst) = unit
  rw [measurePreserving_fst.map_eq,measurePreserving_snd.map_eq,half_double]

lemma z_pres : MeasurePreserving (fun p : Tr => p.2.2) μ₃ unit := by
  let M := unit.prod unit
  have h : Measurable (fun p : Tr => p.2.2) := by fun_prop
  have h₁ : Measurable (fun x : ℝ × ℝ => min x.1 x.2) := by fun_prop
  have h₂ : Measurable (fun x : ℝ × ℝ => max x.1 x.2) := by fun_prop
  have happ : M.map (fun x => min x.1 x.2) + M.map (fun x => max x.1 x.2) =
      M.map Prod.fst + M.map Prod.snd := by
    ext A hA
    rw [add_apply, add_apply,Measure.map_apply h₁ hA, Measure.map_apply h₂ hA,
      Measure.map_apply measurable_fst hA,Measure.map_apply measurable_snd hA]
    rw [← measure_union_add_inter _ (measurable_snd (α := ℝ) hA),← measure_union_add_inter _ (h₂ hA)]
    · congr 2
      all_goals
        ext ⟨x,y⟩
        rcases le_total x y with hl|hl
        · simp [min_eq_left hl,max_eq_right hl]
        · simp [min_eq_right hl,max_eq_left hl, or_comm,and_comm]
  refine ⟨h,?_⟩
  rw [map3 h]
  change (2:ℝ≥0∞)⁻¹ • (M.map (fun x => min x.1 x.2)+M.map (fun x => max x.1 x.2)) = unit
  rw [happ]
  unfold M
  rw [measurePreserving_snd.map_eq,measurePreserving_fst.map_eq,half_double]

lemma q_pres : MeasurePreserving (fun x : Qu => x.1.1) μ₄ unit := by
  have hf : Measurable (fun x : Qu => x.1.1) := by fun_prop
  refine ⟨hf,?_⟩
  rw [μ₄,Measure.map_smul _ hf.aemeasurable,Measure.map_add _ _ hf,Measure.map_add _ _ hf,
    Measure.map_map hf atomA_meas,Measure.map_map hf atomB_meas]
  change (3:ℝ≥0∞)⁻¹ • ((μ₃.prod unit).map (Prod.fst ∘ Prod.fst) +
      μ₃.map Prod.fst + μ₃.map Prod.fst) = unit
  rw [(t_pres.comp measurePreserving_fst).map_eq,t_pres.map_eq, third_triple]

instance prob4 : IsProbabilityMeasure μ₄ := by
  constructor
  have h := congrArg (fun m : Measure ℝ => m univ) q_pres.map_eq
  simpa [Measure.map_apply q_pres.measurable] using h

lemma r_pres : MeasurePreserving Prod.snd μ₄ unit := by
  refine ⟨measurable_snd,?_⟩
  rw [μ₄,Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_add _ _ measurable_snd,
    Measure.map_add _ _ measurable_snd,Measure.map_map measurable_snd atomA_meas,
    Measure.map_map measurable_snd atomB_meas,measurePreserving_snd.map_eq]
  change (3:ℝ≥0∞)⁻¹ • (unit + μ₃.map (fun p => p.2.1) + μ₃.map (fun p => p.2.2)) = unit
  rw [s_pres.map_eq,z_pres.map_eq, third_triple]

def law3 : PairLaw Tr := ⟨μ₃,Prod.fst,fun p => p.2.2,t_pres,z_pres⟩
def law4 : PairLaw Qu := ⟨μ₄,fun p => p.1.1,Prod.snd,q_pres,r_pres⟩

end
end OddSpin.Replica

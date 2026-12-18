module
public import Bethe.SiteMean

@[expose] public section
namespace Bethe.CM.Config
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable (C : Config) {W c : ℝ} {D : Data W} (K : Fields D)

variable (hc : 0 < c)

def center (c : ℝ) := (∑ v, emptyValue K c (C.deg v)) / C.size
def deviation (c : ℝ) (ω : C.Sample W) :=
  Average.centered (fun v => noise K c (C.deg v)) ω.2.1

theorem uncoupled_eq (ω : C.Sample W) :
    (C.model hc ω).uncoupled = C.deviation K c ω + C.center K c := by
  rw [deviation,Average.centered,center,← add_div,← sum_add_distrib]
  simp only [noise,sub_add_cancel]
  rfl

theorem fields_mp :
    MeasurePreserving (fun ω : C.Sample W => ω.2.1) (C.law K) (C.fields K) :=
  (measurePreserving_fst (ν:=copies C.E D.weights)).comp
    (μa:=C.law K) (measurePreserving_snd (μ:=equiprobable C.Wire))

include hc

theorem center_bound :
    |C.center K c - emptyValue K c 0| ≤ C.average * scale c W := by
  have he : emptyValue K c 0 = (∑ _ : C.V, emptyValue K c 0) / C.size := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ C.size_pos.ne']
  rw [center,he,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos C.size_pos,
    average,div_mul_eq_mul_div,C.total_sum,sum_mul]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun v _ => shift K hc _)) C.size_pos.le

theorem dev_bound :
    (∫ ω, |C.deviation K c ω| ∂C.law K)^2 ≤ (scale c W)^2 / C.size := by
  have hm : Measurable (fun x : C.V → Mark W =>
      |Average.centered (fun v => noise K c (C.deg v)) x|) :=
    continuous_abs.measurable.comp ((Finset.measurable_fun_sum univ fun v _ =>
      (noise_meas K c (C.deg v)).comp (measurable_pi_apply v)).div_const _)
  have he := expectation (C.fields_mp K) hm
  refine (congrArg (· ^ 2) he).trans_le ?_
  exact Average.error_bound (fun v => K.kernel (C.deg v)) (fun v => noise K c (C.deg v))
    (fun _ => noise_meas ..) (fun _ => noise_bound K hc _) (fun _ => noise_center K hc _)

theorem dev_int : Integrable (C.deviation K c) (C.law K) :=
  (C.fields_mp K).integrable_comp_of_integrable (Average.centered_int (fun v => K.kernel (C.deg v)) (fun v => noise K c (C.deg v))
    (fun _ => noise_meas ..) (fun _ => noise_bound K hc _))

theorem pointwise (ω : C.Sample W) :
    |C.observable hc ω - emptyValue K c 0| ≤
      |C.deviation K c ω| + C.average * (scale c W + W/2) := by
  let M := C.model hc ω
  have hl := M.uncoupled_lower
  have hu : M.original ≤ M.uncoupled + C.average * W/2 := by
    rw [← C.tariff]
    exact M.uncoupled_upper (C.bounded hc ω)
  have he : 0 ≤ C.average * W / 2 :=
    div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) C.size_pos.le) D.cap) (by norm_num)
  change |M.original - _| ≤ _
  have hx : M.uncoupled = C.deviation K c ω + C.center K c := C.uncoupled_eq K hc ω
  rcases abs_le.mp (C.center_bound K hc) with ⟨hb,ha⟩
  rcases abs_le.mp (le_refl |C.deviation K c ω|) with ⟨h₁,h₂⟩
  apply abs_le.mpr
  constructor <;> linarith

end
end Bethe.CM.Config

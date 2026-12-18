module
public import Bethe.RegularDerivative

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


def value (d c w : ℝ) := sSup (phi d c w '' Set.Ici 0)
def Opt (d c w v : ℝ) := 0 ≤ v ∧ ∀ t, 0 ≤ t → phi d c w t ≤ phi d c w v

theorem Opt.value_eq (h : Opt d c w v) : value d c w = phi d c w v := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨v,h.1,rfl⟩,by rintro _ ⟨a,ha,rfl⟩;exact h.2 a ha⟩

theorem Opt.fixed (h : Opt d c w v) (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) :
    defect d c w v = 0 := by
  rcases h.1.eq_or_lt with hv|hv
  · rw [← hv,defect_zero]
  have hm : IsMaxOn (phi d c w) (Set.Ici 0) v := fun {t} ht => h.2 t ht
  have he := (hm.isLocalMax (Ici_mem_nhds hv)).hasDerivAt_eq_zero (phi_deriv hc hw d v)
  exact (mul_eq_zero.mp he).resolve_left (prefactor_pos hd hc hw _).ne'

theorem Opt.bound (h : Opt d c w v) (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) :
    v ≤ log (1+w) :=
  ((defect_iff hc hw _ _).mp (h.fixed hd hc hw)).symm.trans_le (g_le hc hw _)

theorem opt_exists (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) :
    ∃ v, Opt d c w v := by
  have hl := log_nonneg (show 1 ≤ 1+w by linarith)
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hl)
    (phi_continuous hc hw d).continuousOn
  refine ⟨v,hv.1,fun t ht => ?_⟩
  rcases le_or_gt t (log (1+w)) with h|h
  · exact hm (show t ∈ Set.Icc (0:ℝ) (log (1+w)) from ⟨ht,h⟩)
  exact le_trans (phi_decr hd hc hw h (fun x hx => defect_neg hc hw d hx.1)).le
    (hm (Set.right_mem_Icc.mpr hl))

theorem below_value (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    phi d c w v ≤ value d c w := by
  obtain ⟨t,ht⟩ := opt_exists hd hc hw
  exact (ht.2 v hv).trans_eq ht.value_eq.symm

theorem scalar_maximum (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w) :
    IsGreatest ((fun u => Phi d c w (exp u)) '' Set.Ici 0) (value d c w) := by
  obtain ⟨v,hv⟩ := opt_exists hd hc hw
  refine ⟨⟨(d-1)*v,mul_nonneg (by linarith) hv.1,
    (phi_coord hd c w v).trans hv.value_eq.symm⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  let t := u/(d-1)
  have he : rho d t = exp u := by unfold rho t; rw [mul_div_cancel₀ _ (by linarith : d-1 ≠ 0)]
  change Phi d c w (exp u) ≤ _
  rw [← he,phi_coord hd]
  exact below_value hd hc hw (div_nonneg hu (by linarith))

theorem disordered (d : ℝ) (hc : 0 < c) (hw : 0 ≤ w) :
    phi d c w 0 = log (1+c) + d/2 * log (1+w/(1+c)) := by
  have h : 0 < 1+c := by positivity
  have h' : 0 < 1+w/(1+c) := by positivity
  have he : A c w 1 = (1+c)^2 * (1+w/(1+c)) := by unfold A;field_simp
  rw [phi,rho_zero,he,log_mul (by positivity) h'.ne',log_pow,Q,mul_zero,exp_zero]
  norm_num; ring

theorem line (hc : 0 < c) (hw : 0 ≤ w) : value 2 c w = log (1+c+w) := by
  have hh : Opt 2 c w 0 := by
    refine ⟨le_rfl,fun t ht => ?_⟩
    rcases ht.eq_or_lt with h|h
    · exact le_of_eq (congrArg (phi 2 c w) h.symm)
    apply le_of_lt (phi_decr (by norm_num) hc hw h ?_)
    intro x hx
    have he := one_lt_exp_iff.mpr hx.1
    have hf : rho 2 x = exp x := by norm_num [rho]
    rw [defect_ratio,hf]
    nlinarith only [mul_pos (sub_pos.mpr he) (show 0 < exp x+c by positivity)]
  rw [hh.value_eq,disordered 2 hc hw,show (2:ℝ)/2=1 by norm_num,one_mul,
    ← log_mul (by positivity) (by positivity)]
  congr 1; field_simp

end
end Bethe.Regular

module

public import Capacity.Check

/-! The information supplied by a parity reply is the difference
of two parity entropies, including for asymmetric inputs and zeros. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace FD

def xor (p q : FD B₂) := p.bind (fun b ↦ q.map (b+·))

theorem magnetic_xor (p q : FD B₂) :
    ((p.xor q).magnetic:ℝ) = (p.magnetic:ℝ) * (q.magnetic:ℝ) := by
  simp only [mag_spin, xor,bind_E,map_E,spin_add,mul_left,mul_right]

theorem xor_flat (q : FD B₂) : fair.xor q = fair := by
  apply ext_E
  intro f
  simp only [xor,bind_E,map_E]
  rw [fair.swap q (fun a b ↦ f (a+b))]
  simp only [fair_shift,const]

theorem xor_row (p q : FD B₂) :
    (p.xor q).ent = bits ((p.magnetic:ℝ) * (q.magnetic:ℝ)) := by
  rw [bin_ent,magnetic_xor]

end FD

namespace Ch
variable {I : Type} [Fintype I] [DecidableEq I] (x : I → BC)

/-- Predictive distribution when the distinguished bit has arbitrary law. -/
theorem predict_check (p : FD B₂) :
    p.bind (check x).law = (feeds x).join fun y ↦ p.xor (parts x y) := by
  apply FD.ext_E
  intro f
  change (Data x × B₂) → ℝ at f
  rw [funext (check_law x),FD.bind_E,FD.join_E]
  simp only [FD.join_E,FD.xor,FD.bind_E,FD.map_E]
  exact FD.swap p (feeds x) fun a b ↦ (givenData x b).E fun d ↦ f (b,a+par d)

theorem info_check (p : FD B₂) :
    (check x).info p = (feeds x).E (fun y ↦ (p.xor (parts x y)).ent) -
                          (feeds x).E (fun y ↦ (parts x y).ent) := by
  have he (b : B₂) : ((check x).law b).ent =
      (feeds x).ent + (feeds x).E (fun y ↦ (parts x y).ent) := by
    rw [check_law,FD.ent_join]
    exact congrArg ((feeds x).ent + ·) (FD.agree _ fun y ↦
      FD.ent_map_inj _ (b+·) (add_right_injective b))
  rw [info,FD.pay,predict_check,FD.ent_join,funext he,p.const]
  ring

theorem residual_check :
    (check x).residual fair = (feeds x).E (fun y ↦ (parts x y).ent) := by
  rw [residual,info_check]
  simp only [FD.xor_flat,FD.const,sub_sub_cancel]

theorem gain_check (e : BC) :
    (check x).gain fair e + (check x).residual fair =
      (e.observed.tensor (feeds x)).E
        (fun z ↦ ((e.posterior z.1).xor (parts x z.2)).ent) := by
  rw [gain_post,residual_check,FD.tensor_E]
  simp only [info_check,FD.sub,FD.const,sub_add_cancel]

theorem gain_spectrum (e : BC) :
    HasSum (fun j ↦ coeff j * (1-moment e.spectrum j * ∏ i, moment (x i).spectrum j))
      ((check x).gain fair e + (check x).residual fair) := by
  let d := e.observed.tensor (feeds x)
  let f (z : e.Y × Data x) := ((e.posterior z.1).xor (parts x z.2)).magnetic
  have hm (j : ℕ) : moment (d.atomic f) j = moment e.spectrum j * ∏ i, moment (x i).spectrum j := by
    unfold d
    rw [moment,FD.atomic_E,spectrum_moment,FD.tensor_E]
    simp only [monomial,f,FD.magnetic_xor,par_mag,mul_pow,← prod_pow,FD.mul_left,FD.mul_right]
    congr 1
    simp only [spectrum_moment]
    exact FD.pi_E_prod (fun i ↦ (x i).observed) (fun i y ↦ (((x i).bias y:ℝ)^2)^(j+1))
  have hs := law_series (d.atomic f)
  simp_rw [hm] at hs
  rw [gain_check]
  rw [H,FD.atomic_E] at hs
  simp_rw [FD.bin_ent]
  exact hs

theorem residual_spectrum :
    HasSum (fun j ↦ coeff j * (1-∏ i,moment (x i).spectrum j))
        ((check x).residual fair) := by
  simpa only [spectrum_H,check_moment] using law_series (check x).spectrum

/-- Adding an extra socket to the omitted list. -/
theorem row_spectrum (x : I → BC) (a : I) (e : BC)
    (h : x a = e) :
    (check fun i : {i // i ≠ a} ↦ x i).gain fair e +
      (check fun i : {i // i ≠ a} ↦ x i).residual fair = (check x).residual fair := by
  subst e
  have h1 := gain_spectrum (fun i : {i // i ≠ a} ↦ x i) (x a)
  refine HasSum.unique (h1.congr_fun ?_) (residual_spectrum x)
  intro j
  rw [← Finset.prod_subtype (univ.erase a) (show ∀ i, i ∈ univ.erase a ↔ i ≠ a from by simp)
    (fun i ↦ moment (x i).spectrum j),mul_prod_erase _ (fun i ↦ moment (x i).spectrum j) (mem_univ a)]

end Ch
end
end Capacity


module
public import Bethe.Separator
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

theorem spin_unit {c : ℝ} (hc : 0 < c) (s : ℝ) : UnitProb (spin c s) :=
  ⟨(spin_pos hc s).le,(spin_lt hc s).le⟩

namespace Graph
variable {G : Graph} {c : ℝ} (b : G.V → ℝ) (w : G.E → ℝ)

def addField (s : ℝ) (i : G.V) := b i + s
def scaleW (s : ℝ) (e : G.E) := exp s * w e

theorem nn_scale {w : G.E → ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ scaleW (G:=G) w s :=
  fun e => mul_nonneg (exp_pos _).le (hw e)

def tiltW (c a s : ℝ) (A : Finset G.E) := G.weight c (addField b s) (scaleW w (a*s)) A
def tiltZ (c a s : ℝ) := G.Z c (addField b s) (scaleW w (a*s))

def tiltScore (c a s : ℝ) (A : Finset G.E) := a * Model.bitMass A +
  ∑ i, G.color c (addField b s) A i

def logField (c : ℝ) (S : Finset G.V) (s : ℝ) := log (exp (∑ i ∈ S, addField (G:=G) b s i) + c)

theorem sum_addField (S : Finset G.V) (s : ℝ) :
    (∑ i ∈ S, addField (G:=G) b s i) = (∑ i ∈ S, b i) + S.card * s := by
  simp [addField,sum_add_distrib]

theorem logField_diff (hc : 0 < c) (S : Finset G.V) (s : ℝ) :
    HasDerivAt (logField b c S) (S.card * spin c (∑ i ∈ S, addField b s i)) s := by
  unfold logField
  simp only [sum_addField]
  have h := ((((hasDerivAt_id' s).const_mul (S.card:ℝ)).const_add (∑ i ∈ S, b i)).exp.add_const c)
  have hd := h.log (by dsimp; positivity)
  simp only [mul_one] at hd
  rw [spin,← mul_div_assoc,mul_comm (S.card:ℝ) (exp _)]
  exact hd

theorem tilt_factor (hc : 0 < c) (a s : ℝ) (A : Finset G.E) :
    tiltW b w c a s A = (∏ e ∈ A, w e) *
      exp (a * Model.bitMass A * s + ∑ C ∈ G.comps A, logField b c C s) := by
  have he (C : Finset G.V) :
      exp (logField b c C s) = exp (∑ i ∈ C,addField (G:=G) b s i)+c := exp_log (by positivity)
  rw [tiltW,weight,exp_add,exp_sum,Model.bitMass,mul_comm a (A.card:ℝ), mul_assoc _ a s,exp_nat_mul]
  simp only [scaleW,prod_mul_distrib,prod_const,he,clusters]; ring

theorem spin_sum (c : ℝ) (A : Finset G.E) :
    (∑ S ∈ G.comps A, (S.card : ℝ)*spin c (∑ i ∈ S, b i)) = ∑ i, G.color c b A i := by
  rw [sum_components]
  exact sum_congr rfl fun i _ => mul_div_cancel_left₀ _ (by exact_mod_cast (comp_pos A i).ne')

theorem tiltW_diff (hc : 0 < c) (a s : ℝ) (A : Finset G.E) :
    HasDerivAt (fun t => tiltW b w c a t A) (tiltW b w c a s A * tiltScore b c a s A) s := by
  have hd := HasDerivAt.fun_sum (u:=G.comps A) (fun C _ => logField_diff b hc C s)
  rw [spin_sum] at hd
  have hh := (((hasDerivAt_id' s).const_mul (a * Model.bitMass A)).fun_add hd).exp.const_mul
    (∏ e ∈ A, w e)
  simp only [mul_one,← mul_assoc] at hh
  simp only [tilt_factor b w hc,tiltScore]
  exact hh

theorem tiltZ_diff (hc : 0 < c) (a s : ℝ) :
    HasDerivAt (tiltZ b w c a) (∑ A, tiltW b w c a s A * tiltScore b c a s A) s :=
  HasDerivAt.fun_sum (u:=univ) (fun A _ => tiltW_diff b w hc a s A)

theorem score_mono (hc : 0 < c) (a : ℝ) (A : Finset G.E) :
    Monotone (fun s => tiltScore b c a s A) := by
  intro s t h
  unfold tiltScore
  exact add_le_add le_rfl (sum_le_sum fun i _ => (spin_strict hc).monotone
    (sum_le_sum fun j _ => add_le_add le_rfl h))

theorem score_diff (hc : 0 < c) (a s : ℝ) (A : Finset G.E) :
    DifferentiableAt ℝ (fun t => tiltScore b c a t A) s := by
  unfold tiltScore color spin addField
  fun_prop (disch := positivity)

end Graph
end
end Bethe

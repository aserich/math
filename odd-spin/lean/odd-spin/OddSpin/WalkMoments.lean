module
public import OddSpin.HeatDice

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Heat
noncomputable section
open Real Set OneStep


/-! # All powers of the tilted terminal magnetization -/

def JetClass : ℕ → (ℝ → ℝ) → Prop
  | 0,f => EG f ∧ ∃ C, ∀ x, |f x| ≤ C*cosh x
  | k+1,f => EG f ∧ ∃ g, (∀ x, HasDerivAt f (g x) x) ∧ JetClass k g

lemma JetClass.linear {k : ℕ} {f g : ℝ → ℝ} (hf : JetClass k f)
    (hg : JetClass k g) (a b : ℝ) : JetClass k (fun x => a*f x+b*g x) := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨hf,C,hC⟩ := hf
    obtain ⟨hg,D,hD⟩ := hg
    refine ⟨((eg_const _).mul hf).add ((eg_const _).mul hg),|a| *C+|b| *D,fun x => ?_⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hD x) (abs_nonneg _))
  | succ k ih =>
    obtain ⟨hf,u,hu,h₁⟩ := hf
    obtain ⟨hg,v,hv,h₂⟩ := hg
    exact ⟨((eg_const _).mul hf).add ((eg_const _).mul hg),_,fun x =>
      ((hu x).const_mul a).add ((hv x).const_mul b),ih h₁ h₂⟩

def obs (m : ℝ) (j : ℕ) (x : ℝ) := tiltWeight m x * tanh x^j

lemma obs_eg (m : ℝ) (j : ℕ) : EG (obs m j) :=
  (tilt_eg m).mul (terminal.egu.pow _)

lemma obs_deriv (m : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (obs m j)
      ((j:ℝ)*obs m (j-1) x+(m-j)*obs m (j+1) x) x := by
  have h := terminal.dw m x
  rw [Leaf.first,terminal_wt] at h
  change HasDerivAt _ (m*(tiltWeight m x*tanh x)) _ at h
  convert h.mul ((tanh_deriv x).pow j) using 1
  · rfl
  cases j with
  | zero => simp [obs]
  | succ j => simp [obs,pow_succ]; ring

lemma obs_class (m : Coeff) (j k : ℕ) : JetClass k (obs m j) := by
  induction k generalizing j with
  | zero =>
    refine ⟨obs_eg _ _,tiltWeight m 0*2,fun x => ?_⟩
    have hi := weight_shift terminal m 0 x
    rw [zero_add,terminal_wt] at hi
    rw [obs,abs_mul,abs_of_pos (tiltWeight_pos _ _),abs_pow]
    exact (mul_le_of_le_one_right (tiltWeight_pos _ _).le
      (pow_le_one₀ (abs_nonneg _) (abs_tanh_lt_one x).le)).trans
      (hi.trans_eq (mul_assoc _ _ _).symm)
  | succ k ih =>
    exact ⟨obs_eg _ _,_,obs_deriv _ _,(ih (j-1)).linear (ih (j+1)) _ _⟩

lemma obs_clt (m : Coeff) (j : ℕ) (t : ℝ) :
    ∃ C : ℝ, ∀ (n : ℕ) (h : ℝ), h ∈ Icc (0:ℝ) 1 → n*h^2=t →
      |walk h (obs m j) n 0 - H t (obs m j) 0| ≤ C*h := by
  obtain ⟨hf,u,du,hu⟩ := obs_class m j 3
  obtain ⟨hu,v,dv,hv⟩ := hu
  obtain ⟨hv,w,dw,hw⟩ := hv
  obtain ⟨hw,C,hC⟩ := hw
  have h : Three (obs m j) u v w C := ⟨hf,hu,hv,hw,du,dv,dw,hC⟩
  exact ⟨_,fun _ _ hh he => h.clt hh he⟩


end
end OddSpin.Heat

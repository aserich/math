module
public import OddSpin.UniformStarLaw

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-!
## The unrestricted functional, directly with uniforms

A list of r exponents takes precisely r+1 independent uniforms per
mark. Paths are zero-padded beyond this finite prefix. In particular
there is no extra ancestor, sign kernel, or thermal readout in the
definition of the competitor. All incident fields share the mesh but
are integrated with the product law at each step.
-/
open ProbabilityTheory Real
open scoped NNReal

structure Trial where
  levels : List ℝ
  ordered : (0 :: (levels ++ [1])).Pairwise (· < ·)
  spin : (ℕ → U) → ℝ
  measurable : Measurable spin
  bound : ∀ z, |spin z| ≤ 1

def Mark.one (Y : Literal.Mark) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) : Trial where
  levels := [m]
  ordered := by simp [hm.1,hm.2]
  spin z := Y.spin (z 0) (z 1)
  measurable := Y.measurable.comp (show Measurable (fun z : ℕ → U => (z 0,z 1)) by fun_prop)
  bound _ := Y.bound _ _

variable {A : Type}

def join (x : A) (z : ℕ → A) : ℕ → A
  | 0 => x
  | i+1 => z i

@[fun_prop] lemma measurable_join [MeasurableSpace A] {B : Type} [MeasurableSpace B]
    {x : B → A} {z : B → ℕ → A} (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun b => join (x b) (z b)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i with
  | zero => exact hx
  | succ i => exact (measurable_pi_apply i).comp hz

variable [Zero A] [MeasurableSpace A]

def roll (μ : Measure A) : List ℝ → ((ℕ → A) → ℝ) → ℝ
  | [], g => g 0
  | m::ms, g => log (∫ x, exp (m * roll μ ms (fun z => g (join x z))) ∂μ) / m

def cascade (ms : List ℝ) (μ : Measure A) (g : (ℕ → A) → ℝ) :=
  ∫ u, roll μ ms (fun z => g (join u z)) ∂μ

def uniform (k : ℕ) := Measure.pi (fun _ : Fin k => (volume : Measure U))

instance (k) : IsProbabilityMeasure (uniform k) := by unfold uniform; infer_instance

abbrev Block (k : ℕ) := Fin k → U

def product (X : Trial) {k : ℕ} (u : ℕ → Block k) :=
  ∏ i, X.spin (fun j => u j i)

def bond (X : Trial) (p : ℕ) (a : ℝ) (e : ℝ) :=
  cascade X.levels (uniform p) (fun u => log (1 + e*a*product X u))

def siteAt (X : Trial) (k n : ℕ) (a : ℝ) (e : Fin n → Bool) :=
  cascade X.levels (Measure.pi (fun _ : Fin n => uniform k))
    (fun u => log (valueAt a (fun i => sign (e i) * product X (fun j => u j i))))

def degreeValue (X : Trial) (k : ℕ) (a : ℝ) (n : ℕ) :=
  ∑ e, fair n e * siteAt X k n a e

def J (X : Trial) (p : ℕ) (b a : ℝ) :=
  (∫ n, degreeValue X (p-1) a n ∂poissonMeasure (rate p b a)) -
    b^2/a^2*((p:ℝ)-1) * ((bond X p a 1 + bond X p a (-1))/2)

def unrestricted (p : ℕ) (b a : ℝ) := ⨅ X : Trial, J X p b a

lemma roll_meas {B : Type} [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ]
    (ms : List ℝ) {g : B → (ℕ → A) → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun b => roll μ ms (g b)) := by
  induction ms generalizing B with
  | nil => exact hg.comp (measurable_id.prodMk measurable_const)
  | cons m ms ih =>
    simp only [roll]
    apply Measurable.div_const
    apply Measurable.log
    apply meas_int
    apply Measurable.exp
    apply Measurable.const_mul
    refine ih (g := fun w : B × A => fun z => g w.1 (join w.2 z)) ?_
    exact hg.comp (measurable_fst.fst.prodMk (measurable_join measurable_fst.snd measurable_snd))

lemma roll_mem (μ : Measure A) [IsProbabilityMeasure μ] {ms : List ℝ} (hp : ∀ m ∈ ms, 0 < m)
    {g : (ℕ → A) → ℝ} (hg : Measurable g)
    {x y : ℝ} (h : ∀ z, g z ∈ Icc x y) : roll μ ms g ∈ Icc x y := by
  induction ms generalizing g with
  | nil => exact h _
  | cons m ms ih =>
    have hm := hp m (by simp)
    have h₀ : Measurable (fun u => roll μ ms (fun z => g (join u z))) :=
      roll_meas μ ms (g:=fun u z => g (join u z))
        (hg.comp (measurable_join measurable_fst measurable_snd))
    have h₁ (u) : roll μ ms (fun z => g (join u z)) ∈ Icc x y :=
      ih (fun i hi => hp _ (List.mem_cons_of_mem _ hi)) (hg.comp (by fun_prop)) (fun _ => h _)
    have hi := int_mem μ (f := fun u => exp (m * roll μ ms (fun z => g (join u z))))
      (x:=exp (m*x)) (y:=exp (m*y)) (h₀.const_mul m).exp (fun u =>
        ⟨exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h₁ u).1 hm.le),
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h₁ u).2 hm.le)⟩)
    have he := log_mem (exp_pos _) hi
    rw [log_exp,log_exp] at he
    rw [roll]
    exact ⟨(le_div_iff₀ hm).mpr (by rw [mul_comm];exact he.1),
      (div_le_iff₀ hm).mpr (by rw [mul_comm y];exact he.2)⟩

lemma cascade_mem (X : Trial) (μ : Measure A) [IsProbabilityMeasure μ]
    {g : (ℕ → A) → ℝ} (hg : Measurable g)
    {x y : ℝ} (h : ∀ z, g z ∈ Icc x y) : cascade X.levels μ g ∈ Icc x y := by
  apply int_mem
  · exact roll_meas μ _ (g:=fun u z => g (join u z))
      (hg.comp (measurable_join measurable_fst measurable_snd))
  · exact fun u => roll_mem μ
      (fun m hm => (List.pairwise_cons.mp X.ordered).1 m (List.mem_append_left _ hm))
      (hg.comp (by fun_prop)) (fun _ => h _)

end
end OddSpin.Literal

module
public import OddSpin.SelectedPressure

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Removing the padded tail of a path

The implementation of each tower takes a sequence as input. It inserts
zeros beyond the last level. Here we verify the exact range of costs
if one instead supplies only a vector of r+1 independent uniforms.
-/

/-- A finite mesh and a Borel function on precisely its r+1 seeds. -/
structure FiniteTrial where
  levels : List ℝ
  ordered : (0 :: (levels ++ [1])).Pairwise (· < ·)
  spin : (Fin (levels.length+1) → U) → ℝ
  measurable : Measurable spin
  bound : ∀ z, |spin z| ≤ 1

def takeSeeds {A : Type} (r : ℕ) (u : ℕ → A) (i : Fin r) := u i.val

def padSeeds {A : Type} [Zero A] {r : ℕ} (u : Fin r → A) (i : ℕ) :=
  if h : i < r then u ⟨i,h⟩ else 0

def FiniteTrial.trial (X : FiniteTrial) : Trial where
  levels := X.levels
  ordered := X.ordered
  spin u := X.spin (takeSeeds _ u)
  measurable := X.measurable.comp (show Measurable (takeSeeds (A:=U) (X.levels.length+1)) from
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)
  bound _ := X.bound _

def Trial.finite (X : Trial) : FiniteTrial where
  levels := X.levels
  ordered := X.ordered
  spin u := X.spin (padSeeds u)
  measurable := X.measurable.comp (show Measurable (@padSeeds U _ (X.levels.length+1)) from by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i < X.levels.length + 1
    · simp only [padSeeds,dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [padSeeds,dite_eq_right h]
      exact measurable_const)
  bound _ := X.bound _

variable {A : Type} [Zero A] [MeasurableSpace A]

lemma roll_agree (μ : Measure A) (ms : List ℝ) (f g : (ℕ → A) → ℝ)
    (h : ∀ z, (∀ i, ms.length ≤ i → z i = 0) → f z = g z) :
    roll μ ms f = roll μ ms g := by
  induction ms generalizing f g with
  | nil => exact h 0 (fun _ _ => rfl)
  | cons m ms ih =>
    rw [roll,roll]
    congr 2
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg
      (fun r => Real.exp (m*r)) (ih _ _ (fun z hz => h (join x z) (by
        intro i hi
        cases i with
        | zero => simp at hi
        | succ i => exact hz i (Nat.le_of_succ_le_succ hi)))))

lemma cascade_agree (μ : Measure A) (ms : List ℝ) (f g : (ℕ → A) → ℝ)
    (h : ∀ z, (∀ i, ms.length < i → z i = 0) → f z = g z) :
    cascade ms μ f = cascade ms μ g :=
  integral_congr_ae (Eventually.of_forall fun u => roll_agree μ ms _ _ fun z hz =>
    h (join u z) (by
      intro i hi
      cases i with
      | zero => omega
      | succ i => exact hz i (Nat.le_of_lt_succ hi)))

lemma prefix_product (X : Trial) {k : ℕ} (u : ℕ → Block k)
    (hu : ∀ i, X.levels.length < i → u i = 0) :
    product X.finite.trial u = product X u := by
  refine Finset.prod_congr rfl fun j _ => congrArg X.spin ?_
  ext i
  by_cases h : i < X.levels.length+1
  · simp [padSeeds,takeSeeds,h]
  · simp [padSeeds,h,hu i (by omega)]

theorem prefix_cost (X : Trial) (p : ℕ) (b a : ℝ) :
    J X.finite.trial p b a = J X p b a := by
  have he (e) : bond X.finite.trial p a e = bond X p a e := by
    unfold bond
    refine cascade_agree (uniform p) X.levels _ _ ?_
    exact fun z hz => congrArg (fun r => Real.log (1+e*a*r)) (prefix_product X z hz)
  have hs (n : ℕ) (e : Fin n → Bool) :
      siteAt X.finite.trial (p-1) n a e = siteAt X (p-1) n a e := by
    unfold siteAt
    refine cascade_agree (Measure.pi (fun _ : Fin n => uniform (p-1))) X.levels _ _ ?_
    intro z hz
    refine congrArg Real.log (congrArg (valueAt a) (funext fun j => ?_))
    exact congrArg (fun r => sign (e j) * r)
      (prefix_product X (fun i => z i j) (fun i hi => congrFun (hz i hi) j))
  simp only [J,he,degreeValue,hs]

theorem unrestricted_finite (p : ℕ) (b a : ℝ) :
    unrestricted p b a = ⨅ X : FiniteTrial, J X.trial p b a := by
  unfold unrestricted iInf
  apply congrArg sInf
  ext j
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨X.finite,prefix_cost X p b a⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.trial,rfl⟩


end
end OddSpin.Literal

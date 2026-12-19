module
public import OddSpin.BorelProduct

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Grouping independent descendants and reading the log tower
A block of k uniforms is kept together as a single seed. At every
cut its image is the product of k independent magnetizations. -/
variable {k n : ℕ} {m : ℝ} {ms : List ℝ} {A : Type} [MeasurableSpace A] [Zero A]

def Driven (μ : Measure A) : (rs : List ℝ) → ((ℕ → A) → ℝ) → Spins rs → Prop
  | [], f, x => f 0 = polar x
  | _::rs,f,x => ∃ r : A → Spins rs, MeasurePreserving r μ (unroll x).toMeasure ∧
    ∀ a, Driven μ rs (fun u => f (join a u)) (r a)

def groupSpin (f : Fin k → Seeds → ℝ) (u : ℕ → Block k) :=
  ∏ j, f j (fun t => u t j)

theorem product_law (f : Fin k → Seeds → ℝ) (x : Fin k → Spins ms)
    (h : ∀ i, Represents ms (f i) (x i)) :
    Driven (uniform k) ms (groupSpin f) (combine k ms x) := by
  induction ms generalizing f with
  | nil =>
    simp only [Driven,combine,polar_encode,groupSpin]
    exact Finset.prod_congr rfl fun i _ => h i
  | cons m ms ih =>
    simp only [Represents] at h
    choose r hr he hu using h
    have hh := preserve_vec (μ:=fun _ : Fin k => (volume : Measure U))
      (ν:=fun i => (unroll (x i)).toMeasure) (f:=r) (fun i => ⟨hr i,he i⟩)
    let w (a : Block k) := fun j => r j (a j)
    have hw : MeasurePreserving w (uniform k) (vectorLaw x).toMeasure := by
      simpa only [uniform,vectorLaw,ProbabilityMeasure.toMeasure_pi] using! hh
    have ht : MeasurePreserving (combine k ms) (vectorLaw x).toMeasure
        (unroll (combine k (m::ms) x)).toMeasure := ⟨(combine_cont _ _).measurable,rfl⟩
    rw [Driven]
    refine ⟨_,ht.comp hw,fun a => ?_⟩
    have hc (z : ℕ → Block k) (i : Fin k) :
        (fun j => join a z j i) = join (a i) (fun t => z t i) := by
      funext j; cases j <;> rfl
    simp only [groupSpin,hc]
    exact ih (fun i u => f i (join (a i) u)) (w a) (fun i => hu i _)

lemma multiply_law (X : Literal.Trial) {x : Nested (mesh X.levels)}
    (h : Represents (0::X.levels) X.spin x) (k : ℕ) :
    Driven (uniform k) (0::X.levels) (product X (k:=k)) (multiply k x) :=
  product_law (ms:=0::X.levels) (k:=k) (fun _ => X.spin) (fun _ => x) (fun _ => h)

/-- A zero exponent averages the log value. -/
def bill (μ : Measure A) (m : ℝ) (g : A → ℝ) :=
  if m = 0 then ∫ x, g x ∂μ else Real.log (∫ x, Real.exp (m * g x) ∂μ) / m

omit [Zero A] in
lemma bill_map {B : Type} [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    {r : A → B} (hr : MeasurePreserving r μ ν) (m : ℝ) {g : B → ℝ} (hg : Measurable g) :
    bill ν m g = bill μ m (fun u => g (r u)) := by
  simp only [bill,←hr.map_eq,integral_map hr.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_map hr.measurable.aemeasurable (hg.const_mul m).exp.aestronglyMeasurable]

variable {B : Type} [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [CompactSpace B]
theorem bill_cont (m : ℝ) {g : B → ℝ} (hg : Continuous g) :
    Continuous (fun p : ProbabilityMeasure B => bill p.toMeasure m g) := by
  by_cases h : m = 0
  · simp only [bill,h,ite_true]
    exact ProbabilityMeasure.continuous_integral_continuousMap (⟨g,hg⟩ : C(B,ℝ))
  have he : Continuous (fun z => Real.exp (m*g z)) := (continuous_const.mul hg).rexp
  simp only [bill,ite_eq_right h]
  refine Continuous.div_const (Continuous.log
    (ProbabilityMeasure.continuous_integral_continuousMap (⟨_,he⟩ : C(B,ℝ))) ?_) _
  intro p
  apply ne_of_gt
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (cont_int he)).mpr
  simp [Function.support, Real.exp_ne_zero]

def quoteN (F : (Fin n → Val) → ℝ) : (rs : List ℝ) → (Fin n → Spins rs) → ℝ
  | [], x => F (fun i => mag (x i))
  | m::rs,x => bill (vectorLaw x).toMeasure m (quoteN F rs)

theorem quote_cont {F : (Fin n → Val) → ℝ} (h : Continuous F) (rs : List ℝ) :
    Continuous (quoteN F rs) := by
  induction rs with
  | nil =>
    rw [show quoteN F [] = (fun x : Fin n → Nested [1] => F fun i => mag (x i)) from
      funext fun _ => quoteN.eq_1 ..]
    exact h.comp (continuous_pi fun i => mag_cont.comp (continuous_apply i))
  | cons m ms ih =>
    rw [show quoteN F (m::ms) = (fun x : Fin n → Spins (m::ms) =>
      bill (vectorLaw x).toMeasure m (quoteN F ms)) from funext fun _ => quoteN.eq_2 ..]
    exact (bill_cont _ ih).comp (vector_cont (m:=m) (ms:=ms))


end
end OddSpin.Literal

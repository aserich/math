module
public import OddSpin.BorelGames

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Cascades evaluated on the directing laws
The root at exponent zero and all subsequent positive exponents use
the same pullback identity. -/
variable {A : Type} [MeasurableSpace A] [Zero A] {μ : Measure A}
  {n : ℕ} {m : ℝ} {ms : List ℝ}

def ladderLog (μ : Measure A) : List ℝ → ((ℕ → A) → ℝ) → ℝ
  | [], g => g 0
  | m::rs,g => bill μ m (fun u => ladderLog μ rs (fun z => g (join u z)))

omit [Zero A] in
lemma bill_congr {f g : A → ℝ} (h : ∀ a, f a = g a) : bill μ m f = bill μ m g :=
  congrArg (bill μ m) (funext h)

lemma log_roll (ho : Kernel.ordered ms) (g : (ℕ → A) → ℝ) :
    ladderLog μ ms g = roll μ ms g := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih =>
    simp only [ladderLog,bill,roll,ite_eq_right ho.1.ne',ih ho.2.2]

lemma log_cascade (ho : Kernel.ordered ms) (g : (ℕ → A) → ℝ) :
    ladderLog μ (0::ms) g = cascade ms μ g := by
  simp only [ladderLog,bill,ite_true,cascade,log_roll ho]

def quote1 (F : ℝ → ℝ) : (rs : List ℝ) → Spins rs → ℝ
  | [], x => F (polar x)
  | m::rs,x => bill (unroll x).toMeasure m (quote1 F rs)

theorem quote1_cont {F : ℝ → ℝ} (h : Continuous (fun z : Val => F z.val)) (rs : List ℝ) :
    Continuous (quote1 F rs) := by
  induction rs with
  | nil =>
    rw [show quote1 F [] = (fun x : Nested [1] => F (polar x)) from funext fun _ => quote1.eq_1 ..]
    exact h.comp mag_cont
  | cons m ms ih =>
    rw [show quote1 F (m::ms) = (fun x : Spins (m::ms) =>
      bill (unroll x).toMeasure m (quote1 F ms)) from funext fun _ => quote1.eq_2 ..]
    exact (bill_cont _ ih).comp (show Continuous (unroll (m:=m) (ms:=ms++[1])) from continuous_id)

theorem one_log {f : (ℕ → A) → ℝ} {x : Spins ms} (h : Driven μ ms f x)
    {F : ℝ → ℝ} (hc : Continuous (fun z : Val => F z.val)) :
    ladderLog μ ms (fun u => F (f u)) = quote1 F ms x := by
  induction ms generalizing f with
  | nil => exact congrArg F h
  | cons m ms ih =>
    obtain ⟨r,hr,hf⟩ := h
    rw [ladderLog,quote1,bill_map hr _ (quote1_cont hc ms).measurable]
    apply bill_congr
    exact fun i => ih (hf i)

def narrow (F : (Fin n → ℝ) → ℝ) (v : Fin n → Val) := F (fun i => (v i).val)

theorem many_logs [IsProbabilityMeasure μ]
    {f : Fin n → (ℕ → A) → ℝ} {x : Fin n → Spins ms} (h : ∀ i, Driven μ ms (f i) (x i))
    {F : (Fin n → ℝ) → ℝ} (hc : Continuous (narrow F)) :
    ladderLog (Measure.pi (fun _ : Fin n => μ)) ms
      (fun u => F fun i => f i (fun j => u j i)) = quoteN (narrow F) ms x := by
  induction ms generalizing f with
  | nil => exact congrArg F (funext fun i => h i)
  | cons m ms ih =>
    simp only [Driven] at h
    choose r hr he using h
    let w (a : Fin n → A) := fun j => r j (a j)
    have hw : MeasurePreserving w (Measure.pi (fun _ : Fin n => μ)) (vectorLaw x).toMeasure := by
      simpa only [vectorLaw,ProbabilityMeasure.toMeasure_pi] using! preserve_vec hr
    rw [ladderLog,quoteN,bill_map hw _ (quote_cont hc _).measurable]
    apply bill_congr
    intro a
    have hh (u : ℕ → Fin n → A) (i : Fin n) :
        (fun j => join a u j i) = join (a i) (fun j => u j i) := by
      funext j; cases j <;> rfl
    simp only [hh]
    exact ih (f:=fun i u => f i (join (a i) u)) (x:=w a) (fun i => he i _)


end
end OddSpin.Literal

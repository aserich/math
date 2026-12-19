module

public import OddSpin.Evaluation

@[expose] public section

namespace OddSpin.Boolean
open Kernel
noncomputable section


/-!
After all the other bits of a positive table have been integrated, its
two columns form a Weight. Neither column is assumed to be normalized.
The table is sampled jointly at the root and all descendant levels.
-/

abbrev BitMean := {z : ℝ // |z| ≤ 1}

def signed (flip : Bool) (x : ℝ) : ℝ := if flip then -x else x

def column (w : Weight) (z : ℝ) :=
  ((1+z)*w.up+(1-z)*w.dn)/2

def tableLog (flip : Bool) (p : Weight × BitMean) :=
  Real.log (column p.1 (signed flip p.2.val))

def unaryLog (flip : Bool) (p : ℝ × BitMean) :=
  Real.log (1 + p.1 * signed flip p.2.val)

theorem normalized (w : Weight) (z : ℝ) :
    column w z = mass w * (1 + spinMean w*z) := by
  have hp := add_pos w.pos_up w.pos_dn
  unfold column mass spinMean
  field_simp
  ring

theorem normalized_log (flip : Bool) (w : Weight) (z : BitMean) :
    tableLog flip (w,z) - Real.log (mass w) = unaryLog flip (spinMean w,z) := by
  have hb : |signed flip z.val| ≤ 1 := by cases flip <;> simpa [signed] using z.property
  have hv : |spinMean w * signed flip z.val| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans_lt (spin_interior _)
  have hc : 0 < 1+spinMean w*signed flip z.val := by linarith [(abs_lt.mp hv).1]
  dsimp only [tableLog,unaryLog]
  rw [normalized, Real.log_mul (mass_pos _).ne' hc.ne']
  ring

theorem message_bound {a : ℝ} (w : Weight) (hu : (1-a)*w.up ≤ (1+a)*w.dn)
    (hd : (1-a)*w.dn ≤ (1+a)*w.up) : |spinMean w| ≤ a := by
  have hp := add_pos w.pos_up w.pos_dn
  rw [spinMean,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith

def logMass (w : Weight) := Real.log (mass w)

def message (ms : List ℝ) (μ : Tree Weight ms) : Tree ℝ ms :=
  push ms spinMean (changed ms logMass μ)

/-- The normalized unary is evaluated under the tilted table law.
The independent trial for the distinguished input is unchanged. -/
theorem conditional_message {ms : List ℝ} (ho : ordered ms) (flip : Bool)
    (μ : Tree Weight ms) (ν : Tree BitMean ms) :
    value ms (tableLog flip) (product ms μ ν) - value ms logMass μ =
      value ms (unaryLog flip) (product ms (message ms μ) ν) := by
  rw [value_change ho, message, value_pair_push]
  refine congrArg (fun G => value ms G _) ?_
  funext p
  exact normalized_log flip p.1 p.2

def fairLog (f : Bool → ℝ) := (f false + f true) / 2

def table (ms : List ℝ) (μ : Law (Tree Weight ms)) (ν : Law (Tree BitMean ms)) :=
  -μ.avg (fun x => ν.avg (fun z => fairLog (fun flip =>
    value ms (tableLog flip) (product ms x z))))

def cost (ms : List ℝ) (η : Law (Tree ℝ ms)) (ν : Law (Tree BitMean ms)) :=
  -η.avg (fun y => ν.avg (fun z => fairLog (fun flip =>
    value ms (unaryLog flip) (product ms y z))))

def normalization (ms : List ℝ) (μ : Law (Tree Weight ms)) :=
  -μ.avg (value ms logMass)

/-- Both signs see the same normalization and the same changed kernel. -/
theorem literal {ms : List ℝ} (ho : ordered ms)
    (μ : Law (Tree Weight ms)) (ν : Law (Tree BitMean ms)) :
    table ms μ ν - normalization ms μ = cost ms (μ.map (message ms)) ν := by
  have hh (x : Tree Weight ms) (z : Tree BitMean ms) :
      fairLog (fun t => value ms (unaryLog t) (product ms (message ms x) z)) =
        fairLog (fun t => value ms (tableLog t) (product ms x z)) - value ms logMass x := by
    simp only [fairLog,← conditional_message ho]
    ring
  simp only [table,normalization,cost,Law.map_avg,hh,Law.sub,Law.const]
  ring

theorem literal_difference {ms : List ℝ} (ho : ordered ms)
    (μ : Law (Tree Weight ms)) (x q : Law (Tree BitMean ms)) :
    table ms μ x - table ms μ q =
      cost ms (μ.map (message ms)) x - cost ms (μ.map (message ms)) q := by
  rw [← literal ho,← literal ho]
  ring

/-- Join consecutive substitutions by their common mixed table values.
Every summand uses one legal unary substitution with coefficient one. -/
theorem secant {ms : List ℝ} (ho : ordered ms) (p : ℕ)
    (μ : ℕ → Law (Tree Weight ms)) (x q : ℕ → Law (Tree BitMean ms))
    (mixed : ℕ → ℝ)
    (h₁ : ∀ i < p, mixed i = table ms (μ i) (x i))
    (h₂ : ∀ i < p, mixed (i+1) = table ms (μ i) (q i)) :
    mixed 0 - mixed p =
      ∑ i ∈ Finset.range p, (cost ms ((μ i).map (message ms)) (x i) -
        cost ms ((μ i).map (message ms)) (q i)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,← ih (fun i h => h₁ i (by omega)) (fun i h => h₂ i (by omega)),
        ← literal_difference ho, ← h₁ p (by omega), ← h₂ p (by omega)]
    ring

end
end OddSpin.Boolean

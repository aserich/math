module
public import Erasure.Report

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}
variable {X : Type} [TopologicalSpace X] {E : Eval X}
    {f : X → ℝ}
variable {D K : Rate Bool} {e : Prop}

/-- Track upper bounds and their equality cases through the same induction. -/
def Falls (e : Prop) (x y : ℝ) := x ≤ y ∧ (e → x = y)

theorem Falls.rfl (e : Prop) (x : ℝ) : Falls e x x := ⟨le_rfl,fun _ => Eq.refl _⟩

theorem Falls.trans (hu : Falls e x y) (hv : Falls e y a) : Falls e x a :=
  ⟨hu.1.trans hv.1,fun h => (hu.2 h).trans (hv.2 h)⟩

theorem Falls.mean {g : X → ℝ} (l : Mean E) (hf : Continuous f) (hg : Continuous g)
    (hu : ∀ x, Falls e (f x) (g x)) : Falls e (E f) (E g) :=
  ⟨l.mono hf hg fun x => (hu x).1,fun h => congrArg E (funext fun x => (hu x).2 h)⟩

def exactSign (x : ℝ) := x = 0 ∨ x = 1

/-- Attach an independently drawn reliability, exposed to the decoder. -/
def noise (E : Eval X) (f : X → ℝ) : Rate Bool :=
  fun g => E fun x => soft (f x) g

def curve (E : Eval X) (f : X → ℝ) (i : ℕ) := E (fun x => rem (f x) i)

structure TrialRule (e : Prop) (D : Rate Bool) (t : ℕ → ℝ) : Prop where
  regular : Chan D 2
  weight : Weight t
  test : ∀ (p : Bias) (q : ℕ → ℝ), Weight q →
    Falls e (av (out p D) (fun u => bill q (mag u))) (bill (fun i => q i*t i) (mag p))

theorem trial_skip (e : Prop) : TrialRule e skipObs (fun _ => 1) := by
  refine ⟨skip_chan (by norm_num),Weight.one,fun p q _ => ?_⟩
  simp [skip_out,av_pure,Falls]

theorem noise_chan (l : Mean E) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Chan (noise E f) 2 := by
  let v : X × Bool → Bool → ℝ := fun z c => 1+bit z.2*(bit c*f z.1)
  have hc : Continuous v :=
    continuous_pi fun _ => continuous_const.add
      ((continuous_of_discreteTopology (f := bit) |>.comp continuous_snd).mul
        (continuous_const.mul (hf.comp continuous_fst)))
  have ha := l.pair (draw_mean fair id)
  change Chan (push (pair E (draw fair id)) v) 2
  refine ⟨⟨(ha.map hc).toRegular,by norm_num,Supports.push_map ha.pos hc ?_⟩,(ha.map hc).unit,?_⟩
  · intro z _ c
    have hu : |bit z.2*(bit c*f z.1)| ≤ 1 := by simp [abs_mul,hb]
    change 0 ≤ 1+bit z.2*(bit c*f z.1) ∧ 1+bit z.2*(bit c*f z.1) ≤ 2
    constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
  · intro i
    change E (fun x => fair.E fun y => 1+bit y*(bit i*f x)) = 1
    have he (x : X) : (fair.E fun y => 1+bit y*(bit i*f x)) = 1 := by
      rw [fair_E,show bit true = -1 from rfl,show bit false = 1 from rfl]
      ring
    simp_rw [he,l.const]

theorem noise_ct (hf : Continuous f) {g : (Bool → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (fun x => soft (f x) g) :=
  Selection.Dist.continuous_E continuous_const fun _ => hg.comp
    (continuous_pi fun _ => continuous_const.add (continuous_const.mul (continuous_const.mul hf)))

theorem edge_bill (he : exactSign y) :
    combine q x y = bill (fun i => q i * rem y i) x := by
  rcases he with rfl|rfl
  · simp [combine,plus,minus,rem,mon]; ring
  have hh (t : ℝ) : t*(bill q (t/t)) = 0 := by
    by_cases h : t = 0
    · simp [h]
    simp [div_self h]
  have h₀ : (1+x)/2 * bill q (plus x 1) = 0 := by
    rw [plus,mul_one,add_comm x 1,div_mul_eq_mul_div,hh,zero_div]
  have h₁ : (1-x)/2 * bill q (minus x 1) = 0 := by
    rw [minus,mul_one,← neg_sub 1 x,neg_div,bill_neg,div_mul_eq_mul_div,hh,zero_div]
  rw [combine,mul_one,h₀,h₁]
  simp [rem,mon,bill,amount]


end
end OnePool.Erasure

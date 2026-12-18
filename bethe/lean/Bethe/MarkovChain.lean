module
public import Bethe.MarkovDraw

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {T : Tree} {c w a b t W : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

variable {p q : ℝ}

variable (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ)


def step (v : T.V) (i : ℕ) (s : Bool) := next c (T.w v i) (T.flip u v i) s

/-- Root and child sampling with independent uniforms indexed by words.
Unused words, including immediate backtracks, are ignored. -/
def sample (v : T.V) (p : ℝ) (z : Orchard ℝ) : List ℕ → Bool
  | [] => draw p (z [])
  | i::l => sample (T.move v i) (step T c u v i (draw p (z []))) (Orchard.child z i) l

def S (v : T.V) (p : ℝ) (l : List ℕ) (z : Orchard ℝ) := bit (sample T c u v p z l)

theorem S_unit (v : T.V) (p : ℝ) (l : List ℕ) (z : Orchard ℝ) :
    UnitProb (S T c u v p l z) := bit_unit _

theorem meas (v : T.V) (p : ℝ) (l : List ℕ) :
    Measurable (S T c u v p l) := by
  induction l generalizing v p with
  | nil =>
    have he : S T c u v p [] = fun z => if z [] ≤ p then 1 else 0 := by
      funext z; simp only [S,sample,bit,draw]; split <;> simp
    rw [he];exact Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
      measurable_const measurable_const
  | cons i l ih =>
    have he : S T c u v p (i::l) = fun z => if z [] ≤ p then
        S T c u (T.move v i) (step T c u v i true) l (Orchard.child z i)
      else S T c u (T.move v i) (step T c u v i false) l (Orchard.child z i) := by
      funext z; simp only [S,sample,draw]; split <;> rfl
    have hm : Measurable (fun z : Orchard ℝ => Orchard.child z i) :=
      Measurable.of_eval (fun l => measurable_pi_apply (i::l))
    rw [he]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
      ((ih _ _).comp hm) ((ih _ _).comp hm)

def mean (v : T.V) (p : ℝ) (l : List ℕ) := ∫ z, S T c u v p l z ∂law
def joint (v : T.V) (p : ℝ) (l : List ℕ) :=
  ∫ z, S T c u v p [] z * S T c u v p l z ∂law
def covariance (v : T.V) (p : ℝ) (l : List ℕ) :=
  joint T c u v p l - mean T c u v p [] * mean T c u v p l

theorem mean_root (v : T.V) (hp : UnitProb p) : mean T c u v p [] = p := by
  have he := draw_step hp 0 (fun s _ => bit s) (fun _ => measurable_const) (fun s _ => bit_unit s)
  unfold mean S
  simp only [sample]
  simpa [bit] using he

theorem joint_root (v : T.V) (hp : UnitProb p) : joint T c u v p [] = p := by
  refine Eq.trans ?_ (mean_root T c u v hp)
  apply integral_congr_ae
  filter_upwards with z
  unfold S bit; split <;> simp

theorem mean_cons (v : T.V) (hp : UnitProb p) (i : ℕ) (l : List ℕ) :
    mean T c u v p (i::l) =
      p * mean T c u (T.move v i) (step T c u v i true) l +
      (1-p) * mean T c u (T.move v i) (step T c u v i false) l := by
  simp only [mean,S,sample]
  exact draw_step hp i (fun s => S T c u (T.move v i) (step T c u v i s) l)
    (fun s => meas _ _ _ _ _ _) (fun s => S_unit _ _ _ _ _ _)

theorem joint_cons (v : T.V) (hp : UnitProb p) (i : ℕ) (l : List ℕ) :
    joint T c u v p (i::l) =
      p * mean T c u (T.move v i) (step T c u v i true) l := by
  let f (s : Bool) (z : Orchard ℝ) :=
    bit s * S T c u (T.move v i) (step T c u v i s) l z
  have he := draw_step hp i f (fun s => measurable_const.mul (meas _ _ _ _ _ _)) (by
    intro s z;cases s
    · simp [f,bit,UnitProb]
    simpa [f,bit] using S_unit T c u (T.move v i) (step T c u v i true) l z)
  simp only [joint,S,sample]
  refine he.trans ?_
  simp [f,mean,bit,S]

end
end Bethe.Tree.Markov

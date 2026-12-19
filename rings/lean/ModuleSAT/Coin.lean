module
public import ModuleSAT.Control

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

def qn (n : ℕ) := 1 / (n+1:ℝ)
theorem qn_pos (n : ℕ) : 0 < qn n := by unfold qn; positivity
theorem qn_le (n : ℕ) : qn n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)

def coin (n : ℕ) : Dist Bool :=
  ⟨fun b => if b then qn n else 1 - qn n,by
    rintro (_|_)
    · exact sub_nonneg.mpr (qn_le _)
    · exact (qn_pos _).le
  ,by simp⟩

theorem coin_E (n : ℕ) (f : Bool → ℝ) :
    (coin n).E f = f false + qn n * (f true - f false) := by
  simp [Dist.E,coin]
  ring

def flags (n k : ℕ) := iid (coin n) k
def bump (f : Config Bool (k+1) → ℝ) (b : Bool) (z : Config Bool k) :=
  f (Fin.cons b z)
def linearPart (f : Config Bool k → ℝ) :=
  ∑ i, (f (tick i) - f (blank k))

theorem flags_step (n : ℕ) (f : Config Bool (k+1) → ℝ) :
    (flags n (k+1)).E f = (flags n k).E (bump f false) +
      qn n * ((flags n k).E (bump f true) - (flags n k).E (bump f false)) := by
  rw [flags,iid_succ,coin_E]
  rfl

theorem blank_succ (f : Config Bool (k+1) → ℝ) :
    f (blank (k+1)) = bump f false (blank k) := by
  apply congrArg f
  funext i
  cases i using Fin.cases <;> simp [blank]

theorem linear_succ (f : Config Bool (k+1) → ℝ) :
    linearPart f = bump f true (blank k) - bump f false (blank k) +
      linearPart (bump f false) := by
  have he : f (tick 0) = bump f true (blank k) := by
    apply congrArg f
    funext j
    cases j using Fin.cases <;> simp [tick,blank]
  have hh (i : Fin k) : f (tick i.succ) = bump f false (tick i) := by
    apply congrArg f
    funext j
    cases j using Fin.cases <;> simp [tick,Ne.symm (Fin.succ_ne_zero i)]
  rw [linearPart,Fin.sum_univ_succ,he,blank_succ f]
  simp only [hh,linearPart]

def Osc (f : Config Bool k → ℝ) (a : ℝ) := ∀ z z', |f z - f z'| ≤ a

theorem Osc.bumped {f : Config Bool (k+1) → ℝ} (h : Osc f a) (b : Bool) :
    Osc (bump f b) a := fun _ _ => h _ _

theorem flags_first (n : ℕ) {f : Config Bool k → ℝ} (h : Osc f a) :
    |(flags n k).E f - f (blank k)| ≤ k * qn n * a := by
  induction k with
  | zero =>
    rw [flags,iid_zero,Subsingleton.elim (blank 0) Fin.elim0]
    simp
  | succ k ih =>
    rw [flags_step,blank_succ f,add_sub_right_comm]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (qn_pos _),← Dist.sub,Nat.cast_succ]
    have he := (flags n k).abs_bound (f := fun z => bump f true z - bump f false z)
      (fun z => h _ _)
    linarith [ih (h.bumped false),mul_le_mul_of_nonneg_left he (qn_pos n).le]

/-- First variation of all independent choices with an explicit remainder.
    A repeated use of the distinguished vertex needs no special conditioning. -/
theorem flags_linear (n : ℕ) {f : Config Bool k → ℝ} (h : Osc f a) :
    |(flags n k).E f - f (blank k) - qn n * linearPart f| ≤ k^2 * qn n^2 * a := by
  induction k with
  | zero =>
    rw [flags,iid_zero,Subsingleton.elim Fin.elim0 (blank 0)]
    simp [linearPart]
  | succ k ih =>
    have hh := abs_le.mp (ih (h.bumped false))
    have ht := abs_le.mp (flags_first n (h.bumped true))
    have hf := abs_le.mp (flags_first n (h.bumped false))
    have hp := (qn_pos n).le
    have ha := (abs_nonneg _).trans (h (blank _) (blank _))
    rw [flags_step,blank_succ f,linear_succ,Nat.cast_succ,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left ht.1 hp,mul_le_mul_of_nonneg_left ht.2 hp,
      mul_le_mul_of_nonneg_left hf.1 hp,mul_le_mul_of_nonneg_left hf.2 hp,mul_nonneg (sq_nonneg (qn n)) ha]

end
end ModuleSAT


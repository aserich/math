module
public import OnePool.Coset

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

def addWord (x y : Fin k → Bool) : Fin k → Bool := fun i => x i ^^ y i

theorem word_self (x : Fin k → Bool) : Function.Involutive (addWord x) := by
  intro y
  funext i
  simp [addWord]

theorem sign_product (x y : Bool) : bit (x ^^ y) = bit x * bit y := by
  cases x <;> cases y <;> norm_num [bit]

theorem additive (I : Finset (Fin k)) (x y : Fin k → Bool) :
    wordSign I (addWord x y) = wordSign I x * wordSign I y := by
  unfold wordSign addWord
  simp only [sign_product,prod_mul_distrib]

theorem two_values (x : ℝ) (h : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases abs_cases x with hx|hx
  · exact Or.inl (hx.1.symm.trans h)
  exact Or.inr (by linarith [hx.1])

theorem identifies_hard (I : Finset (Fin k)) :
    Identifies addWord (fun x => wordSign I x = 1) (hard I) := by
  intro f h he
  rw [hard_apply,hard_apply]
  refine fair.eq fun y => he _ ?_
  have hb (z) : |bit y * wordSign I z| = 1 := by rw [abs_mul,abs_bit,abs_sign,mul_one]
  constructor
  · intro z
    change 0 ≤ 1 + bit y * wordSign I z
    linarith [(abs_le.mp (hb z).le).1]
  intro z hz x
  have ha : bit y * wordSign I z = 1 := (two_values _ (hb z)).resolve_right
    fun e => hz (by simp [e])
  dsimp only
  rw [additive,← mul_assoc,ha]
  refine ⟨fun h => by rw [h,mul_one],fun h => ?_⟩
  rw [(two_values _ (abs_sign I x)).resolve_left h]
  ring

def syndromeZero (w : Fin k → Fin m) (x : Fin k → Bool) :=
  ∀ r, wordSign (atCheck w r) x = 1

theorem identifies_batch (h : Binary P b) :
    Identifies addWord (syndromeZero P.check) P.model.factor := by
  change Identifies _ _ (stack P.fac)
  apply identifies_stack (A := fun r x => wordSign (atCheck P.check r) x = 1)
  intro j
  rw [h.exact]
  exact identifies_hard _


end
end OnePool

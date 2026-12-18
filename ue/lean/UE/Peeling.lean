module
public import UE.Readout
public import UE.PartialModel

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


namespace Partial

def emptyRule (A : Type) (k : ℕ) : Rules A Unit k :=
  ⟨uniformLaw Unit, fun _ _ => False, fun _ _ _ _ h => False.elim h⟩

theorem empty_failure (A V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (k : ℕ) (hm : 0 < m) (mode : Sampling) :
    chance (law (emptyRule A k) mode V m) (fun X => ¬∃ z, solves (emptyRule A k) X z) = 1 := by
  refine Eq.trans (Dist.eq _ (g := fun _ => 1) ?_) (Dist.const _ _)
  intro X
  apply keep
  rintro ⟨z,hz⟩
  exact hz ⟨0,hm⟩

end Partial

namespace Peel

variable {V A M : Type} [Fintype M] (W : Rules A M k)
open scoped Classical

def put (v : V → A) (a : A) (u : Option V) := u.elim a v

def splitVar : ((V → A) × A) ≃ (Option V → A) where
  toFun p := put p.1 p.2
  invFun z := (z ∘ some,z none)
  left_inv _ := rfl
  right_inv z := by ext u; cases u <;> rfl

def isolated (X : Sample V M m k) : Sample (Option V) M m k :=
  (fun i j => some (X.1 i j),X.2)

def leaf (X : Sample V M m k) (s : M) (u : Row V k) (j : Fin k) :
    Sample (Option V) M (m+1) k :=
  (Fin.cons (α := fun _ => Row (Option V) k) (Function.update (some ∘ u) j none)
    (isolated X).1,Fin.cons (α := fun _ => M) s X.2)

theorem leaf_solution (X : Sample V M m k) (s : M) (u : Row V k) (j : Fin k)
    (v : V → A) (a : A) :
    solves W (leaf X s u j) (put v a) ↔
      W.test s (Function.update (v ∘ u) j a) ∧ solves W X v := by
  have he : put v a ∘ Function.update (some ∘ u) j none = Function.update (v ∘ u) j a := by
    ext i
    by_cases h : i = j <;> simp [h,put]
  rw [solves,Fin.forall_fin_succ]
  simp only [leaf, Fin.cons_zero, Fin.cons_succ,he]
  rfl

variable [Fintype V] [DecidableEq V] [Fintype A]

theorem isolated_card (X : Sample V M m k) :
    found W (isolated X) = found W X * Fintype.card A := by
  unfold found
  rw [← splitVar.sum_comp,Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  change ∑ _ : A, mask (solves W X v) = _
  simp [mul_comm]

theorem leaf_card (X : Sample V M m k) (s : M) (u : Row V k) (j : Fin k) :
    found W (leaf X s u j) = found W X := by
  unfold found
  rw [← splitVar.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  change ∑ a, mask (solves W (leaf X s u j) (put v a)) = _
  simp only [leaf_solution, mask_and,← sum_mul]
  obtain ⟨a,ha,hu⟩ := W.ue s j (v ∘ u)
  rw [sum_eq_single a,keep ha,one_mul]
  · exact fun b _ hb => drop (fun he => hb (hu b he))
  · simp

variable [Nonempty A]

theorem isolated_invariant (X : Sample V M m k) :
    normalized W (isolated X) = normalized W X := by
  rw [normalized,isolated_card,normalized,Fintype.card_option,surplus,surplus,baseline,baseline,
    Nat.cast_add,Nat.cast_one,show -(((Fintype.card V:ℝ)+1-m)*log (Fintype.card A)) =
      -(((Fintype.card V:ℝ)-m)*log (Fintype.card A))-log (Fintype.card A) by ring,
      exp_sub, exp_log (by positivity)]
  field_simp

omit [Nonempty A] in
theorem leaf_invariant (X : Sample V M m k) (s : M) (u : Row V k) (j : Fin k) :
    normalized W (leaf X s u j) = normalized W X := by
  simp [normalized,leaf_card,surplus,baseline]

end Peel


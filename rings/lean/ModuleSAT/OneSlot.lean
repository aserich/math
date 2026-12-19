module
public import ModuleSAT.Coin

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

variable [NeZero n]

def reroll (p : Fin n) (b : Bool) : Fin (n+1) := if b then 0 else p.succ

theorem uniform_next (f : Fin (n+1) → ℝ) :
    (uni (n+1)).E f = (uni n).E (fun p => (coin n).E (fun b => f (reroll p b))) := by
  simp only [uni_E,coin_E,reroll,qn,Nat.cast_succ,Bool.false_eq_true,↓reduceIte]
  rw [Fin.sum_univ_succ,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  field_simp
  ring

theorem uniform_next_list (f : (Fin k → Fin (n+1)) → ℝ) :
    (iid (uni (n+1)) k).E f =
      (iid (uni n) k).E fun v => (flags n k).E (fun z => f (fun i => reroll (v i) (z i))) := by
  unfold flags
  induction k with
  | zero =>
    rw [iid_zero,iid_zero,iid_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    rw [iid_succ,uniform_next]
    simp only [iid_succ]
    apply Dist.eq
    intro p
    rw [Dist.swap (iid (uni n) k)]
    apply Dist.eq
    intro b
    rw [ih (fun x => f (Fin.cons (reroll p b) x))]
    apply Dist.eq
    intro v
    apply Dist.eq
    intro z
    apply congrArg f
    funext j
    cases j using Fin.cases <;> simp

theorem rerouted (w : Marks G F k) (f : Row G F k (n+1) → ℝ) :
    (rowLaw w (n+1)).E f =
    (rowLaw w n).E (fun r => (flags n k).E (fun z => f (route r z))) := by
  rw [rowLaw,rowLaw,Dist.prod_E,Dist.prod_E]
  exact w.eq fun a => uniform_next_list (fun v => f (a,v))

theorem new_row (w : Marks G F k) (A : Ensemble G (n+1)) (f : Rate (Config G (n+1))) :
    (A ⊠ₘ rowCut w (n+1)).E f =
      A.E fun K => (rowLaw w n).E fun r => (flags n k).E fun z => f (nextK K r z) := by
  rw [join_E,rowCut]
  apply A.eq
  intro K
  rw [Dist.image_E,rerouted]
  rfl

theorem old_row (w : Marks G F k) (A : Ensemble G (n+1)) (f : Rate (Config G (n+1))) :
    (A ⊠ₘ wide (rowCut w n)).E f =
      A.E fun K => (rowLaw w n).E fun r => f (nextK K r (blank k)) := by
  simp only [join_E,wide_E,rowCut,Dist.image_E,nextK,route_blank]

theorem row_draws (w : Marks G F k) (L : Kernel G n)
    (f : Mark G F k → Config (AddSubgroup G) k → ℝ) :
    ((rowLaw w n).E fun r => f r.1 (proj L ∘ r.2)) =
      w.E (fun a => (iid (empirical L) k).E (f a)) := by
  rw [rowLaw,Dist.prod_E]
  exact w.eq fun a => iid_map _ (proj L) k (f a)

theorem row_exposure (w : Marks G F k) (K : Kernel G (n+1)) :
    ((rowLaw w n).E fun r => exposure r.1 (proj (down K) ∘ r.2)) = react w (seen K) := by
  rw [row_draws w (down K) exposure,react,inbox_bill];rfl

theorem row_failures (w : Marks G F k) (K : Kernel G (n+1)) (S : AddSubgroup G) :
    ((rowLaw w n).E fun r => failures r.1 S (proj (down K) ∘ r.2)) = hazards w S (seen K) := by
  rw [row_draws w (down K) (fun a => failures a S),hazards,inbox_charge];rfl

end
end ModuleSAT


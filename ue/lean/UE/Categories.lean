module
public import UE.Orbit

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]

open scoped Classical

theorem categories [DecidableEq Y] (s : X → Y) (p : X → Prop) (F : X → ℝ)
    (hn : ∀ x, 0 ≤ F x) (hb : 0 ≤ b)
    (h : ∀ x, p x → (∑ z ∈ univ.filter (fun z => s z = s x), F z) ≤ b) :
    (∑ x, mask (p x) * F x) ≤ Fintype.card Y * b := by
  let G (x) := mask (p x)*F x
  have hh (y : Y) : (∑ x ∈ univ.filter (fun x => s x = y), G x) ≤ b := by
    by_cases he : ∃ x, p x ∧ s x = y
    · obtain ⟨x,hx,rfl⟩ := he
      exact (sum_le_sum (fun z _ => mul_le_of_le_one_left (hn z) (mask_le _))).trans (h x hx)
    have hz : ∀ x ∈ univ.filter (fun x => s x=y), G x = 0 := by
      intro x hx
      have h' : ¬p x := fun h' => he ⟨x,h',(mem_filter.mp hx).2⟩
      simp [G,drop h']
    rwa [sum_eq_zero hz]
  have hi := sum_le_sum (s := univ) (fun y _ => hh y)
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _),sum_const,card_univ,nsmul_eq_mul] at hi
  exact hi

abbrev Bin (V A : Type) [Fintype V] := A → Fin (Fintype.card V+1)

def bin [DecidableEq A] (z : V → A) : Bin V A :=
  fun a => ⟨hist z a,Nat.lt_succ_of_le (hist_le z a)⟩

omit [DecidableEq V] [Fintype A] in
theorem hist_bin [DecidableEq A] {z w : V → A} (h : bin z = bin w) :
    hist z = hist w := funext fun a => congrArg Fin.val (congrFun h a)

omit [DecidableEq V] in
theorem bin_card (A V : Type) [Fintype V] [Fintype A] [DecidableEq A] :
    (Fintype.card (Bin V A):ℝ) = exp (Fintype.card A * log (Fintype.card V+1:ℝ)) := by
  rw [Real.exp_nat_mul,exp_log (by positivity)]
  simp [Bin]

theorem mask_count (F : X → Prop) :
    (∑ x, mask (F x)) = (Fintype.card (Subtype F):ℝ) := by
  rw [Fintype.card_subtype]
  simp [mask_def]

end
end UE


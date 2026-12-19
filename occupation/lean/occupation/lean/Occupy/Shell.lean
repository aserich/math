module
public import Occupy.Bits

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {I : Type} [Fintype I]

def changes (x y : I → Bool) (c : Bool) : {i // x i = c} → Bool :=
  fun i => decide (y i.val ≠ c)

theorem changes_pop (x y : I → Bool) (c : Bool) :
    pop (changes x y c) true = pop (pair x y) (c,!c) := by
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro i hi
    have h : y i.val ≠ c := by simpa [changes] using (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,Prod.ext i.property
      (by change y i.val = !c; cases c <;> simp_all)⟩
  · intro i hi
    obtain ⟨hx,hy⟩ : x i = c ∧ y i = !c := by simpa [pair] using (mem_filter.mp hi).2
    exact ⟨⟨i,hx⟩,mem_filter.mpr ⟨mem_univ _,by simp [changes,hy]⟩,rfl⟩

theorem changes_iff {x y : I → Bool} (hx : pop x true = a) :
    (pop y true = a ∧ off x y = j) ↔ ∀ c, pop (changes x y c) true = j := by
  simp only [changes_pop,Bool.forall_bool, Bool.not_false,Bool.not_true, off]
  have hu := pop_pair_row x y true
  have hv := pop_pair_col x y true
  omega

variable [DecidableEq I]

def shell (x : I → Bool) (a j : ℕ) := (bits I a).filter (fun y => off x y = j)

@[simp] theorem in_shell {x y : I → Bool} :
    y ∈ shell x a j ↔ pop y true = a ∧ off x y = j := by simp [shell]

theorem shell_card {x : I → Bool} (hn : Fintype.card I = a+b)
    (hx : pop x true = a) (j : ℕ) :
    (shell x a j).card = a.choose j * b.choose j := by
  let T (c : Bool) := bits {i // x i = c} j
  have he : (Fintype.piFinset T).card = a.choose j * b.choose j := by
    simp only [Fintype.card_piFinset,Fintype.prod_bool,T,bits_card,pop_fiber,hx,pop_false hx hn]
  rw [← he]
  refine card_bij (fun y _ => changes x y) ?_ ?_ ?_
  · intro y hy
    exact Fintype.mem_piFinset.mpr fun c => in_bits.mpr ((changes_iff hx).mp
      (in_shell.mp hy) c)
  · intro y _ z _ h
    funext i
    have eq := congrFun (congrFun h (x i)) ⟨i,rfl⟩
    simp [changes] at eq
    cases hx' : x i <;> cases hy' : y i <;> cases hz' : z i <;> simp_all
  · intro f hf
    let y := fun i => if f (x i) ⟨i,rfl⟩ then !(x i) else x i
    have h : changes x y = f := by
      funext c i
      rcases i with ⟨i,rfl⟩
      simp [changes,y]
    refine ⟨y,in_shell.mpr ((changes_iff hx).mpr ?_),h⟩
    rw [h]
    exact fun c => in_bits.mp (Fintype.mem_piFinset.mp hf c)
end
end Occupy

module
public import Bethe.CycleWalk

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset
open scoped Classical

variable {G : Graph} {S T : Finset G.V} {n g : ℕ}


theorem walk_return (v : ℕ → G.V) :
    ∃ n l : ℕ, 0 < n ∧ v (l+n) = v l ∧
      Function.Injective (fun i : Fin n => v (l+i.val)) := by
  let P (n : ℕ) := 0 < n ∧ ∃ l, v (l+n) = v l
  have hp : ∃ n, P n := by
    obtain ⟨i,j,h,he⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨j-i,by omega,i,by rwa [Nat.add_sub_of_le h.le,eq_comm]⟩
    exact ⟨i-j,by omega,j,by rwa [Nat.add_sub_of_le h.le]⟩
  let n := Nat.find hp
  obtain ⟨hn,l,hl⟩ : P n := Nat.find_spec hp
  have hmin {i j : Fin n} (h : i < j) : v (l+i.val) ≠ v (l+j.val) := by
    intro he
    apply Nat.find_min hp (show j.val - i.val < n by omega)
    exact ⟨by omega,l+i.val,by rw [Nat.add_assoc,Nat.add_sub_of_le h.le];exact he.symm⟩
  refine ⟨n,l,hn,hl,fun i j he => ?_⟩
  rcases lt_trichotomy i j with h|h|h
  · exact (hmin h he).elim
  · exact h
  exact (hmin h he.symm).elim

theorem link.endpoints {e : G.E} {i j u v : G.V} (h : G.link e i j) (h' : G.link e u v) :
    i = u ∨ j = u := by
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases h' with ⟨d,k⟩|⟨d,k⟩ <;> grind

/-- Two occurrences of the same edge would either repeat a vertex
or force an immediate traversal of that edge in reverse. -/
theorem walk_cycle {v : ℕ → G.V} {f : ℕ → G.E}
    (h : ∀ i, v i ∈ S ∧ G.link (f i) (v i) (v (i+1)) ∧ f (i+1) ≠ f i) : G.cyclic S := by
  obtain ⟨n,l,hn,he,hinj⟩ := walk_return v
  have hne {i j : Fin n} (hij : i < j) : f (l+i.val) ≠ f (l+j.val) := by
    intro h₁
    have hu := (h (l+i.val)).2.1
    rw [h₁] at hu
    rcases hu.endpoints (h (l+j.val)).2.1 with h₂|h₂
    · exact hij.ne (hinj h₂)
    have hi : i.val + 1 < n := by omega
    rw [Nat.add_assoc] at h₂
    have ha := hinj (a₁:=⟨i.val+1,hi⟩) (a₂:=j) h₂
    have hb : i.val + 1 = j.val := congrArg Fin.val ha
    rw [← hb,← Nat.add_assoc] at h₁
    exact (h (l+i.val)).2.2 h₁.symm
  have hj : Function.Injective (fun i : Fin n => f (l+i.val)) := by
    intro i j h₁
    rcases lt_trichotomy i j with h'|h'|h'
    · exact hne h' h₁ |>.elim
    · exact h'
    exact hne h' h₁.symm |>.elim
  refine ⟨n,⟨hn,⟨_,hinj⟩,⟨_,hj⟩,?_⟩,fun i => (h (l+i.val)).1⟩
  intro i
  have hh : v (l+(circuitNext i).val) = v (l+i.val+1) := by
    unfold circuitNext
    split
    · exact congrArg v (Nat.add_assoc ..).symm
    next ht =>
      change v (l+0) = _
      rw [add_zero,Nat.add_assoc,show i.val+1=n by omega,he]
  change G.link (f (l+i.val)) (v (l+i.val)) (v (l+(circuitNext i).val))
  rw [hh]
  exact (h _).2.1

theorem dense_cycle (hn : S.Nonempty) (hd : S.card ≤ (G.inner S).card) : G.cyclic S := by
  by_cases hl : ∀ e ∈ G.inner S, G.left e ≠ G.right e
  · obtain ⟨T,ht,hT,h⟩ := prune hn hd hl
    obtain ⟨e,_⟩ := card_pos.mp ((card_pos.mpr hn).trans_le hd)
    obtain ⟨v,f,hf⟩ := h.walk hT e
    exact walk_cycle (fun i => ⟨ht (hf i).1,(hf i).2⟩)
  push Not at hl
  obtain ⟨e,h₁,h₂⟩ := hl
  exact cycle_loop h₂ (mem_inner.mp h₁).1

theorem forest_iff : G.Forest S ↔ ¬G.cyclic S := by
  constructor
  · rintro h ⟨n,C,hS⟩
    obtain ⟨T,ht,he,hT⟩ := C.dense
    exact (h T (hT S hS) (card_pos.mp (ht.symm ▸ C.positive))).not_ge (ht.trans_le he)
  intro h T ht hn
  by_contra! h'
  obtain ⟨n,C,hT⟩ := dense_cycle hn h'
  exact h ⟨n,C,fun i => ht (hT i)⟩

theorem girth_iff : G.GirthAtLeast g ↔ ∀ n, G.Cycle n → g ≤ n := by
  constructor
  · intro h n C
    obtain ⟨T,ht,he,_⟩ := C.dense
    apply le_of_not_gt
    intro hn
    exact (h T (card_pos.mp (ht.symm ▸ C.positive)) (ht.trans_lt hn)).not_ge (ht.trans_le he)
  intro h T hn ht
  by_contra! h'
  obtain ⟨n,C,hT⟩ := dense_cycle hn h'
  exact ht.not_ge ((h n C).trans (Cycle.length_le hT))

def cyclicN (G : Graph) (r : ℕ) : ℝ :=
  (univ.filter (fun v => G.cyclic (G.ball v r))).card

theorem cyclicN_eq (G : Graph) (r : ℕ) : G.cyclicN r = G.badN r := by
  have he : G.bad r = univ.filter (fun v => G.cyclic (G.ball v r)) := by
    ext v
    simp [Bad,forest_iff]
  rw [badN,he]
  rfl

end
end Bethe.Graph

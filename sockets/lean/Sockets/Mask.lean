module
public import Sockets.Change

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}
variable {I T : Type} {f g : (S → ℝ) → ℝ}
variable [Fintype S] {R : S → S → Prop} {C c : ℝ}

/-- Replacing all channels seeing one coordinate by experiments blind
    to it. The comparison cost includes the chance of hitting the coordinate. -/
def Mask (R : S → S → Prop) (L : Rate S) (C : ℝ) :=
  ∃ K a, Block K a ∧ Change L K C ∧ ∀ x y, R x y → givenAt K x = givenAt K y

theorem Mask.blind (h : Block L a) (hr : ∀ x y, R x y → givenAt L x = givenAt L y) :
    Mask R L 0 := ⟨_,_,h,Change.refl _,hr⟩

omit [Fintype S] in
theorem Mask.pull (h : Block L a) {v : T → S} [Fintype T] {P : T → T → Prop}
    (hr : ∀ x y, P x y → v x = v y) : Mask P (Selection.pull L v) 0 := by
  refine Mask.blind (h.map v) ?_
  intro x y he
  ext f
  simp only [givenAt,pull_apply,Function.comp_apply,hr x y he]

theorem Mask.drop (h : Block L a) (R : S → S → Prop) : Mask R L (2*a) :=
  ⟨_,_,blank (b := 1) le_rfl,Change.erase h,fun _ _ _ => rfl⟩

theorem Mask.raise (h : Mask R L c) (hle : c ≤ C) : Mask R L C := by
  obtain ⟨K,b,r,s,t⟩ := h
  exact ⟨_,_,r,s.raise hle,t⟩

theorem Mask.times (h : Mask R L c) (r : Mask R M C) (l : Block L a) (m : Block M b) :
    Mask R (L ⋆ₛ M) (c+C) := by
  obtain ⟨K,d,k,hk,j⟩ := h
  obtain ⟨N,e,n,hn,i⟩ := r
  refine ⟨_,_,k.times n,hk.times hn l k m,?_⟩
  intro x y he
  ext f
  simp only [given_times n,j _ _ he,i _ _ he]

theorem mask_pick [Fintype I] (p : Dist I) {U : I → Rate S} {c : I → ℝ}
    (h : ∀ i, Mask R (U i) (c i)) : Mask R (pick p U) (p.E c) := by
  choose V b v l t using h
  obtain ⟨d,hd⟩ := (Set.finite_range b).bddAbove
  have hw (i) := (v i).wider ((hd (Set.mem_range_self i)).trans (le_max_left d 1))
  refine ⟨_,_,pick_block p (le_max_right _ _) hw,change_pick p l,?_⟩
  intro x y he
  exact funext fun f => p.eq fun i => congrFun (t i x y he) f

theorem mask_stack (hb : 1 ≤ b) (h : ∀ i, Block (D i) b) {c : Fin k → ℝ}
    (r : ∀ i, Mask R (D i) (c i)) : Mask R (stack D) (∑ i, c i) := by
  induction k with
  | zero =>
    simp only [stack_nil,univ_eq_empty,sum_empty]
    exact Mask.blind (blank hb) fun _ _ _ => rfl
  | succ k ih =>
    rw [stack_next,Fin.sum_univ_succ]
    have hh (i : Fin k) : Block (Fin.tail D i) b := h i.succ
    exact (r 0).times (ih hh (fun i => r i.succ)) (h 0) (stack_block hb hh)

theorem change_stack (hb : 1 ≤ b) (h : ∀ i, Block (D i) b) (v : ∀ i, Block (E i) b)
    {c : Fin k → ℝ} (r : ∀ i, Change (D i) (E i) (c i)) :
    Change (stack D) (stack E) (∑ i, c i) := by
  induction k with
  | zero =>
    simp only [stack_nil,univ_eq_empty,sum_empty]
    exact Change.refl _
  | succ k ih =>
    rw [stack_next,stack_next,Fin.sum_univ_succ]
    have hh (i : Fin k) : Block (Fin.tail D i) b := h i.succ
    have hv (i : Fin k) : Block (Fin.tail E i) b := v i.succ
    exact (r 0).times (ih hh hv (fun i => r i.succ)) (h 0) (v 0) (stack_block hb hh)

theorem noise_stack (hb : 1 ≤ b) (h : ∀ i, Block (D i) b) :
    Noise (stack D) (k * (2*b)^2) := by
  induction k with
  | zero => simpa only [stack_nil,Nat.cast_zero,zero_mul] using (noise_skip (S := S))
  | succ k ih =>
    rw [stack_next,Nat.cast_succ,add_mul,one_mul,add_comm _ ((2*b)^2)]
    have hh (i : Fin k) : Block (Fin.tail D i) b := h i.succ
    exact Noise.times (h 0) (stack_block hb hh) (h 0).noise (ih hh)
end
end Sockets


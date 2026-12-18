module
public import Sockets.Deck

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y : Type} {t : X → Y} {x y z : X} {g h : Equiv.Perm X} {a b C : ℝ}

variable [Fintype X] {s r : Finset X} {f : Deck t → ℝ}

def acts (t : X → Y) (s : Finset X) : Subgroup (Deck t) where
  carrier := {g | ∀ i ∉ s, g.val i = i}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh := fun i hi => by rw [deck_mul,hh i hi,hg i hi]
  inv_mem' {g} hg := fun i hi => by
    exact (congrArg (g⁻¹.val) (hg i hi)).symm.trans (deck_inv _ _)

abbrev Subdeck (t : X → Y) (s : Finset X) := ↥(acts t s)
instance subdeckFinite (t : X → Y) (s : Finset X) : Fintype (Subdeck t s) :=
  Fintype.ofFinite _

def turn (t : X → Y) (s : Finset X) : Eval (Deck t) :=
  push (Dist.uniform (Subdeck t s)).E Subtype.val

theorem turn_atomic (t : X → Y) (s : Finset X) : Atomic (turn t s) :=
  (atoms _).comp _

omit [Fintype X] in
theorem turn_stays {e : Deck t} (he : e ∈ acts t s) (i : X) (hi : i ∈ s) : e.val i ∈ s := by
  by_contra hn
  exact hn ((e.val.injective (he _ hn)).symm ▸ hi)

theorem turn_le {f g : Deck t → ℝ} (h : ∀ e ∈ acts t s, f e ≤ g e) :
    turn t s f ≤ turn t s g :=
  (Dist.uniform _).mono fun e => h _ e.property

theorem turn_right {e : Deck t} (h : e ∈ acts t s) (f : Deck t → ℝ) :
    turn t s (fun z => f (z*e)) = turn t s f :=
  mean_right (G := Subdeck t s) ⟨e,h⟩ (fun u => f u.val)

theorem turn_twice (h : r ⊆ s) (f : Deck t → ℝ) :
    turn t s (fun z => turn t r (fun e => f (z*e))) = turn t s f := by
  rw [(turn_atomic t s).swap (turn_atomic t r) (fun z e => f (z*e))]
  refine Eq.trans ?_ ((turn_atomic t r).const _)
  exact (Dist.uniform (Subdeck t r)).eq fun e =>
    turn_right (e := e.val) (fun i hi => e.property i fun hr => hi (h hr)) _

theorem turn_empty (f : Deck t → ℝ) : turn t ∅ f = f 1 := by
  refine Eq.trans ?_ ((turn_atomic t ∅).const _)
  exact (Dist.uniform (Subdeck t ∅)).eq fun e =>
    congrArg f (deck_ext fun i => e.property i (notMem_empty _))

theorem turn_univ (f : Deck t → ℝ) : turn t univ f = (shuffle t).E f := by
  have he (z : Deck t) : turn t univ (fun e => f (e*z)) = turn t univ f :=
    turn_right (fun i hi => (hi (mem_univ i)).elim) f
  have hv := (turn_atomic t univ).commute (shuffle t) (fun e z => f (e*z))
  simp only [mean_left,he,(turn_atomic t univ).const,Dist.const] at hv
  exact hv.symm

variable [DecidableEq X]

omit [Fintype X] in
theorem turn_split (x : X) {z : Deck t} (h : z ∈ acts t (insert x s)) :
    ∃ (y : X) (he : t x = t y) (m : Subdeck t s), z = trade he * m.val := by
  let y := z.val x
  have hy : y ∈ insert x s := turn_stays h x (mem_insert_self _ _)
  have he : t x = t y := (keeps z x).symm
  have hm : trade he * z ∈ acts t s := by
    intro i hi
    rw [deck_mul]
    by_cases hx : i = x
    · rw [hx];exact trade_last he
    have hu : i ∉ insert x s := by simp [hx,hi]
    rw [h _ hu,trade_off he hx (fun e => hu (e.symm ▸ hy))]
  exact ⟨y,he,⟨_,hm⟩,by simp [← mul_assoc]⟩

def SwapBound (f : Deck t → ℝ) (C : ℝ) : Prop :=
  ∀ (e z : Deck t) (x y : X) (h : t x = t y),
    |f (e * trade h * z) - f (e*z)| ≤ C

omit [Fintype X] in
theorem SwapBound.shift (h : SwapBound f C) (z : Deck t) :
    SwapBound (fun u => f (z*u)) C := by
  intro u e x y he
  simp only [← mul_assoc]
  exact h (z*u) e x y he

theorem SwapBound.average (h : SwapBound f C) (x : X) {z : Deck t}
    (hz : z ∈ acts t (insert x s)) :
    |turn t s (fun e => f (z*e)) - turn t s f| ≤ C := by
  obtain ⟨y,he,m,rfl⟩ := turn_split x hz
  let u := Dist.uniform (Subdeck t s)
  have hm : turn t s f = u.E fun e => f (m.val*e.val) :=
    (mean_left m (fun e => f e.val)).symm
  rw [hm]
  change |u.E _ - u.E _| ≤ C
  rw [← u.sub]
  exact u.abs_bound fun e => by simpa only [one_mul,mul_assoc] using h 1 (m.val*e.val) x y he
end
end Sockets


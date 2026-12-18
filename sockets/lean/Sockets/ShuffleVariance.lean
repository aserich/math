module
public import Sockets.Subdeck

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y : Type} {t : X → Y} {x y z : X} {g h : Equiv.Perm X} {a b C : ℝ}

variable [Fintype X] {s r : Finset X} {f : Deck t → ℝ}

omit [Fintype X] in
theorem Atomic.decompose {E : Eval X} (r : Atomic E) (V : X → Eval Y) (F : X → Y → ℝ) :
    E (fun x => V x (fun y => (F x y)^2)) - (E fun x => V x (F x))^2 =
      E (fun x => spread (V x) (F x)) + spread E (fun x => V x (F x)) := by
  unfold spread
  rw [r.sub]
  ring

variable [DecidableEq X]

theorem SwapBound.partial (h : SwapBound f C) (s : Finset X) :
    spread (turn t s) f ≤ s.card * C^2 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [spread,turn_empty]
  | @insert x s hx ih =>
    let T := turn t (insert x s)
    let W := turn t s
    let H (z e : Deck t) := f (z*e)
    let G (z : Deck t) := W (H z)
    have rt : Atomic T := turn_atomic _ _
    have hl : T (fun z => spread W (H z)) ≤ s.card * C^2 :=
      (turn_le (f := fun z => spread W (H z)) (g := fun _ => s.card * C^2)
        (t := t) (s := insert x s) fun z _ => ih (h.shift z)).trans_eq (rt.const _)
    have hr : spread T G ≤ C^2 := by
      refine (rt.spread_le G (W f)).trans (le_trans ?_ (rt.const _).le)
      exact turn_le fun _ hz => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h.average x hz) _
    have hu := add_le_add hl hr
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [spread,← turn_twice (subset_insert x s),← turn_twice (subset_insert x s) f]
    exact (rt.decompose (fun _ => W) H).trans_le hu

theorem SwapBound.variance (h : SwapBound f C) :
    spread (shuffle t).E f ≤ Fintype.card X * C^2 := by
  simpa only [spread,turn_univ,card_univ] using h.partial univ

variable {S : Type} [Fintype S] {p : Dist S} {K : Deck t → Rate S} {c d : ℝ}

theorem shuffle_bound (h : ∀ e, Block (K e) b)
    (v : ∀ e, spread (planted p (K e)) (evidence p) ≤ c)
    (u : SwapBound (fun e => gain (K e) p) d) :
    spread (planted p (pick (shuffle t) K)) (evidence p) ≤ c + Fintype.card X * d^2 := by
  have hh := ((shuffle t).mono v).trans_eq ((shuffle t).const _)
  have he := (atoms (shuffle t)).decompose (fun e => planted p (K e)) (fun _ => evidence p)
  simp only [fun e => (h e).planted_log p] at he
  refine Eq.trans_le ?_ (add_le_add hh u.variance)
  rw [← he]
  exact congrArg (fun z => (planted p (pick (shuffle t) K) (fun v => evidence p v^2)) - z^2)
    ((pick_block (shuffle t) (h 1).ge h).planted_log p)
end
end Sockets


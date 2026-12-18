module
public import Sockets.Involvement

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [NeZero n] [NeZero k] {V : Wire n k → Rate Q}

abbrev every (n k : ℕ) [NeZero n] [NeZero k] := Dist.uniform (Wire n k)

theorem every_E (f : Wire n k → ℝ) :
    (every n k).E f = (uni n).E fun r => (uni k).E fun j => f (r,j) := by
  simp only [every,uni,Dist.uniform_E,Fintype.card_prod,Fintype.card_fin,Fintype.sum_prod_type,
    ← sum_div,Nat.cast_mul]
  ring

theorem every_first (f : Fin n → ℝ) (e : Design n tag) :
    (every n k).E (fun x => f (e.val x).1) = (uni n).E f := by
  refine (Dist.uniform_comp e.val (fun x => f x.1)).trans ?_
  rw [every_E]
  simp

def assay (M : Model S Q k) (V : Wire n k → Rate Q) (e : Design n tag) :=
  pick (every n k) fun x => pull (V x) (wire M (e.val x))

theorem assay_block (M : Model S Q k) (h : ∀ x, Block (V x) b) (e : Design n tag) :
    Block (assay M V e) b :=
  pick_block _ (h (0,0)).ge fun i => (h i).map _

theorem assay_mask (M : Model S Q k) (h : ∀ x, Block (V x) b)
    (e : Design n tag) (z : Fin n) : Mask (outside z) (assay M V e) (2*b/n) := by
  let c i := if i=z then 2*b else 0
  have hw (x : Wire n k) : Mask (outside z) (pull (V x) (wire M (e.val x)))
      (c (e.val x).1) := by
    unfold c
    split
    · exact Mask.drop ((h x).map _) _
    next hn => exact Mask.pull (h x) fun _ _ he => congrArg (M.port _) (he _ hn)
  have he := mask_pick (every n k) (c := fun i => c (e.val i).1) hw
  rw [every_first c e,Dist.uniform_E,Fintype.card_fin,show ∑ i, c i = 2*b by simp [c]] at he
  exact he

theorem assay_swap (M : Model S Q k) (h : ∀ x, Block (V x) b)
    (e σ : Design n tag) {x y : Wire n k} (hxy : kind n tag x = kind n tag y) :
    Change (assay M V (e*trade hxy*σ)) (assay M V (e*σ)) (8*b/n) := by
  let F (e : Design n tag) (x : Wire n k) := pull (V x) (wire M (e.val x))
  have hr (e : Design n tag) (x) : Block (F e x) b := (h x).map _
  have hx (i) (ha : i ≠ σ⁻¹.val x) (hb : i ≠ σ⁻¹.val y) :
      F (e*trade hxy*σ) i = F (e*σ) i := by
    dsimp only [F]
    rw [wire_diff e σ hxy ha hb]
  have hu := change_pick (every n k) (two_hit (hr _) (hr _) _ _ hx)
  rw [Dist.uniform_E,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    show 4*b + 4*b = 8*b by ring] at hu
  refine hu.raise (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (h (0,0)).nn)
    (cast_pos n) (le_mul_of_one_le_right (by positivity) ?_))
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)

variable [Nonempty S]

theorem disclosure_wires (S : Type) [Fintype S] [Nonempty S] (e : Design n tag) :
    disclosure S n =
      pick (every n k) (fun x => revealAt (fun z : Config S n => z (e.val x).1)) := by
  ext f
  exact (every_first (fun i => revealAt (fun z : Config S n => z i) f) e).symm

theorem assay_below (M : Model S Q k) (h : ∀ x, Block (V x) b) (e : Design n tag) :
    Dominated (assay M V e) (disclosure S n) := by
  rw [disclosure_wires S e]
  refine dominated_pick _ (h (0,0)).ge (expose_block S).ge
    (fun x => (h x).map _) (fun _ => reveal_block _) ?_
  intro x
  exact reveal_order ((h x).map (M.port (e.val x).2)) (fun z : Config S n => z (e.val x).1)

omit [NeZero k] in
theorem pin_mask (h : (Fintype.card S:ℝ) ≤ b) (z : Fin n) :
    Mask (outside z) (disclosure S n) (2*b/n) := by
  let c (i) := if i=z then 2*b else 0
  have hc (i : Fin n) :
      Mask (outside z) (revealAt (fun x : Config S n => x i)) (c i) := by
    unfold c
    split
    · exact Mask.drop ((reveal_block _).wider h) _
    next hn => exact Mask.pull (expose_block S) fun _ _ he => he _ hn
  have he := mask_pick (uni n) hc
  rw [Dist.uniform_E,Fintype.card_fin,show ∑ i, c i = 2*b by simp [c]] at he
  exact he
end
end Sockets


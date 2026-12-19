module

public import Capacity.Matrices
public import Capacity.Network

/-! The finite lift lemma stated for all nonbacktracking color sequences.
The head is the first color used, including for the matrix construction. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Cover
variable {C : Type} {n : ℕ} (H : Cover C n)

def follow (g : H.G) (w : List C) : H.G := w.foldl (fun h c ↦ H.go c h) g

theorem in_branch (g : H.G) {c : C} {w : List C}
    (hw : (c :: w).IsChain (· ≠ ·)) {r : ℕ} (hr : w.length < r) :
    H.follow g (c :: w) ∈ H.branch r g c := by
  induction w generalizing g c r with
  | nil =>
    cases r with
    | zero => omega
    | succ r => exact H.tip r g c
  | cons d w ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨hne,hd⟩ := List.isChain_cons_cons.mp hw
      exact H.inside r g c d hne (ih (H.go c g) hd (Nat.lt_of_succ_lt_succ hr))

end Cover

theorem Lift.finite_lift (C : Type) [Fintype C] (n R : ℕ) [NeZero R] :
    let H := cover C n R
    R ≤ Fintype.card H.G ∧ Fintype.card H.G ≤ modulus C n^4*R ∧
    (∀ c,Function.Involutive (H.go c)) ∧
    ∀ g c w, (c :: w).IsChain (· ≠ ·) → w.length < n →
      H.follow g (c :: w) ≠ g ∧
      ∀ d v, c ≠ d → (d :: v).IsChain (· ≠ ·) → v.length < n →
        H.follow g (c :: w) ≠ H.follow g (d :: v) := by
  let H := cover C n R
  refine ⟨(size C n R).1,(size C n R).2,H.turn,?_⟩
  intro g c w hw hr
  have ha := H.in_branch g hw hr
  refine ⟨?_,?_⟩
  · intro he
    change H.follow g (c :: w) = g at he
    rw [he] at ha
    exact H.away le_rfl g c ha
  intro d v hcd hv hs he
  exact Set.disjoint_left.mp (H.apart le_rfl g c d hcd) ha (he.symm ▸ H.in_branch g hv hs)

theorem Layout.palette_count {ι : Type} [Fintype ι] (P : Layout ι) :
    (Fintype.card P.Palette:ℝ) = 2*P.C := by
  simp only [Palette,Wire,Fintype.card_prod,Fintype.card_bool,Port,Fintype.card_fin,
    card_coord,C,← Finset.mul_sum]
  push_cast
  ring

end
end Capacity


module

public import Capacity.Site

/-! A visible site can retain the fifteen replies about its own bit
and forget the data about all other users. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (y : Messages ι)

theorem leave_Z (j : P.VPort) : (P.leave Q y j).Z ≤ (y j.1.1 true).Z^15 := by
  let e (a : {a : Fin 16 // a ≠ j.2}) : {b : P.VPort // b ≠ j} :=
    ⟨(j.1,a),fun h ↦ a.property (congrArg Prod.snd h)⟩
  have he : Function.Injective e := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : {b : P.VPort // b ≠ j} ↦ z.1.2) h)
  have hh := Ch.cavity_keep P.prior Q P.read (P.feedV y) j (P.prior_fair j)
    e he (fun a ↦ rfl)
  refine (Ch.Z_anti hh).trans_eq ?_
  rw [Ch.Z_all]
  change (∏ _a : {a : Fin 16 // a ≠ j.2},(y j.1.1 true).Z) = _
  rw [prod_const,card_univ,Fintype.card_subtype_compl]
  simp

theorem send_Z (i : ι) (q : Bool) :
    (P.send Q y i q).Z ≤ (y i q).Z^15 := by
  cases q
  · rw [send_punct,hide_Z]
    exact pow_le_pow_of_le_one (Ch.Z_range _).1 (Ch.Z_range _).2
      (by have := P.d_ge; omega)
  rw [send_visible,Ch.Z_mix]
  exact FD.le _ (fun a ↦ P.leave_Z Q y (P.socket i a))

theorem bit_Z (j : P.Coord) :
    (Ch.focus P.prior (fun u ↦ u j) (P.seen Q y)).Z ≤ (y j.1 true).Z^15 := by
  let a : P.VPort := (j,0)
  have hi : P.leave Q y a ≤ Ch.focus P.prior (P.read a) (P.seen Q y) := by
    apply Ch.focus_mono
    exact (Ch.left _ _).trans (Ch.split_forward Q P.read (P.feedV y) a)
  exact (Ch.Z_anti hi).trans (P.leave_Z Q y a)

end Layout
end
end Capacity


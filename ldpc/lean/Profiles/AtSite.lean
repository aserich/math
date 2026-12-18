module
public import Profiles.Lanes

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

namespace Packet
variable [DecidableEq T] (B : Packet T Q b)
variable {s : ℝ} (hb : 1 ≤ b) (ht : B.active) (h : 0 < s) (x : T → Trial Q)

def port (i : Fin B.d) (j : Fin (B.a i).degree) := B.wiring.vars.number ⟨i,j⟩

omit [DecidableEq T] in
theorem port_inj (i) : Function.Injective (B.port i) :=
  fun _ _ he => Fin.ext (congrArg (fun z : Pins (Owner.toSlots ∘ B.a) => z.2.val)
    (B.wiring.vars.number.injective he))

omit [DecidableEq T] in
theorem at_home (i j) : B.P.home (B.port i j) = i := B.wiring.vars.owns ⟨i,j⟩

omit [DecidableEq T] in
theorem off (i : Fin B.d) (j) (hj : j ∉ Set.range (B.port i)) : i ≠ B.P.home j := by
  intro he
  subst i
  exact hj ⟨(B.wiring.vars.number.symm j).2,B.wiring.vars.number.apply_symm_apply _⟩

def row (x : T → Trial Q) (i : Fin B.d) := keepFor B.P.home (B.P.received 1 (x ∘ B.t)) i

include hb in
theorem row_ok (i j) : Chan (B.row x i j) b :=
  keep_chan _ hb ((B.good hb).feeds ⟨zero_le_one,le_rfl⟩ (x ∘ B.t)) i j

theorem row_at (i j) :
    Same (B.row x i (B.port i j)) ((B.pop hb ht h).taken x (B.a i) j) := by
  rw [row,keepFor,ite_eq_left (B.at_home i j).symm]
  have he := B.incoming hb ht h x (B.port i j)
  rw [show B.t (B.port i j) = (B.a i).tag j from B.wiring.vars.tag ⟨i,j⟩] at he
  exact he

theorem row_off (i j) (hj : j ∉ Set.range (B.port i)) :
    B.row x i j = skipObs := ite_eq_right (B.off i j hj)

theorem site_at (i) : gain (B.P.root 1 (x ∘ B.t) i) (B.P.prior i) =
    (B.pop hb ht h).whole x (B.a i) :=
  same_gain (same_left _ (stack_sub hb (B.row_ok hb x i) (B.port_inj i)
    (B.row_at hb ht h x i) (B.row_off x i))) _

theorem slot_at (i j) :
    Same (stack (omitAt (B.row x i) (B.port i j)))
      (stack (omitAt ((B.pop hb ht h).taken x (B.a i)) j)) := by
  refine stack_sub hb (omit_chan hb (B.row_ok hb x i) _) (B.port_inj i) ?_ ?_
  · intro l
    by_cases he : l = j
    · simp only [he,omitAt,Function.update_self]
      exact Same.refl _
    rw [omitAt,omitAt,Function.update_of_ne ((B.port_inj i).ne he),Function.update_of_ne he]
    exact B.row_at hb ht h x i _
  · intro k hk
    have hu : k ≠ B.port i j := fun e => hk ⟨j,e.symm⟩
    rw [omitAt,Function.update_of_ne hu,B.row_off _ _ _ hk]

theorem without_at (i j) : B.P.without 1 (x ∘ B.t) (B.port i j) =
    (B.pop hb ht h).openPort x (B.a i) j := by
  simp only [Profile.without,B.at_home]
  exact same_out ((B.a i).ok.both (stack_chan hb
    (omit_chan hb (B.row_ok hb x i) _)))
    ((B.a i).ok.both (stack_chan hb (omit_chan hb
      (D := (B.pop hb ht h).taken x (B.a i))
      (fun l => (B.pop hb ht h).feed_ok _ ((B.a i).tag l)) j)))
    (same_left _ (B.slot_at hb ht h x i j)) _

variable [Nonempty Q]
theorem step (i : Fin B.k) :
    B.P.step 1 (x ∘ B.t) i = (B.pop hb ht h).update x (B.t i) := by
  apply av_ext
  intro F hF
  rw [Profile.step,lawSum_av _ _ _ hF,Population.update_formula _ _ _ hF]
  exact lane_formula B.wiring.vars h i (fun j => av (B.P.without 1 (x ∘ B.t) j) F)
    (fun a j => av ((B.pop hb ht h).openPort x a j) F)
    (fun j l => congrArg (fun y => av y F) (B.without_at hb ht h x j l))

end Packet

end
end Profiles


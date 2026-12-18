module
public import Profiles.Incidences
public import Profiles.ProjectCheck

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

def Cap (b C : ℝ) := 0 ≤ C ∧ ∀ x ∈ Set.Icc 0 b, phi x ≤ C
theorem cap (b : ℝ) : ∃ c, Cap b c := by
  obtain ⟨c,hc,hi⟩ := finite_test (isCompact_Icc (a := 0) (b := b)) phi_ct
  exact ⟨c,hc,fun x hx => (le_abs_self _).trans (hi x hx)⟩

namespace Cap
variable (h : Cap b c)
include h

theorem scalar {L : Rate Q} (g : Chan L b) (p : Selection.Dist Q) : |gain L p| ≤ c := by
  rw [abs_of_nonneg (g.gain_nn _)]
  exact g.gain_le h.2 _

theorem known_bound {L : Rate Q} (g : Chan L b) (p : Selection.Dist Q) : |known p L| ≤ c := by
  rw [known_atoms]
  exact p.abs_bound fun i => h.scalar g _

theorem root {L : Rate Q} {D : Fin k → Rate Q} (g : Chan L b)
    (r : ∀ i, Chan (D i) b) (p : Selection.Dist Q) :
    |single p L D| ≤ c * (1+k) := by
  rw [single,abs_of_nonneg ((g.both (stack_chan g.ge r)).gain_nn p)]
  suffices hh : gain (stack D) p ≤ c*k by
    rw [same_gain (g.flip (stack_chan g.ge r))]
    exact ((stack_chan g.ge r).increment g p h.2).trans (by linarith)
  induction k with
  | zero => simp
  | succ k ih =>
    have ht (i : Fin k) : Chan (Fin.tail D i) b := r i.succ
    rw [stack_next,same_gain ((r 0).flip (stack_chan g.ge ht)),Nat.cast_succ,mul_add,mul_one]
    exact ((stack_chan g.ge ht).increment (r 0) p h.2).trans (add_le_add (ih ht) le_rfl)

theorem check (r : Check T Q b) (x : T → Trial Q) : |r.value x| ≤ c :=
  (inputs_mean _).bound (edge_ct r.ok.toRegular) fun _ => h.scalar r.ok.toChan _

theorem subtract (r : Check T Q b) (x : T → Trial Q) :
    |r.deduction x| ≤ c * r.size := by
  rw [Check.deduction,abs_mul,mul_comm c]
  apply mul_le_mul _ (h.check r x) (abs_nonneg _) (Slots.pos _).le
  rw [abs_le,Slots.size]
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) r.degree)]

end Cap

theorem bound_chan {f : (Q → ℝ) → ℝ} (hf : Continuous f) (b : ℝ) :
    ∃ c, ∀ {L : Rate Q}, Chan L b → |L f| ≤ c := by
  obtain ⟨c,_,hc⟩ := finite_test (compact_box Q 0 b) hf
  exact ⟨c,fun {_} h => by simpa only [h.unit,mul_one] using Supports.bound h.supp h.toRules hf hc⟩

end
end Profiles


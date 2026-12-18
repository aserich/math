module
public import Bethe.ConditionalFields

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

/-- Two ordered explorations. Words are stored with newest step first. -/
abbrev Pos := Bool × List ℕ
def top (b : Bool) : Pos := (b,[])
def nextPos (u : Pos) (j : ℕ) : Pos := (u.1,j :: u.2)
def depth (u : Pos) := u.2.length
def stem (u : Pos) := u.2 = []
def parent (u : Pos) : Pos := (u.1,u.2.tail)
def ordinal (u : Pos) := u.2.headD 0

@[simp] theorem stem_top (b : Bool) : stem (top b) := rfl
@[simp] theorem nonstem (u : Pos) (j : ℕ) : ¬stem (nextPos u j) := by simp [stem,nextPos]
@[simp] theorem depth_top (b : Bool) : depth (top b) = 0 := rfl
@[simp] theorem depth_next (u : Pos) (j : ℕ) : depth (nextPos u j) = depth u + 1 := rfl
@[simp] theorem parent_next (u : Pos) (j : ℕ) : parent (nextPos u j) = u := rfl
@[simp] theorem ordinal_next (u : Pos) (j : ℕ) : ordinal (nextPos u j) = j := rfl

theorem as_top {u : Pos} (h : stem u) : top u.1 = u := Prod.ext rfl h.symm

theorem as_next {u : Pos} (h : ¬ stem u) : nextPos (parent u) (ordinal u) = u := by
  obtain ⟨b,_|⟨j,l⟩⟩ := u
  · exact (h rfl).elim
  rfl

theorem below_parent {u : Pos} (h : ¬ stem u) : depth (parent u) + 1 = depth u :=
  (depth_next (parent u) _).symm.trans (congrArg depth (as_next h))

@[elab_as_elim] theorem pos_induction {motive : Pos → Prop}
    (rootCase : ∀ b, motive (top b))
    (stepCase : ∀ u j, motive u → motive (nextPos u j)) (u : Pos) : motive u := by
  obtain ⟨b,l⟩ := u
  induction l with
  | nil => exact rootCase b
  | cons j l ih => exact stepCase (b,l) j ih

/-- Total degree, field color, incoming slot and incoming bond color.
At a root the last two entries are zero. -/
structure Tag where
  deg : ℕ
  site : ℕ
  slot : ℕ
  bond : ℕ
  deriving DecidableEq, Inhabited

instance : Countable Tag :=
  Function.Injective.countable (f:=fun a : Tag => (a.deg,a.site,a.slot,a.bond))
    (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩;simp_all)

def arity (u : Pos) (a : Tag) := if stem u then a.deg else a.deg-1
def outlet (u : Pos) (a : Tag) (j : ℕ) := if stem u then j else skip a.slot j

theorem outlet_inj (u : Pos) (a : Tag) : Function.Injective (outlet u a) := by
  by_cases h : stem u
  · intro j k he;simpa [outlet,h] using he
  exact (by simpa only [outlet,h,ite_false] using skip_inj a.slot :
    Function.Injective (fun j => outlet u a j))

theorem outlet_ne {u : Pos} (h : ¬ stem u) (a : Tag) (j : ℕ) : outlet u a j ≠ a.slot := by
  rw [outlet,ite_eq_right h]
  exact skip_ne _ _

theorem outlet_lt {u : Pos} {a : Tag} {j : ℕ} (hj : j < arity u a) :
    outlet u a j < a.deg := by
  unfold outlet arity at *
  split <;> simp_all only [ite_true,ite_false,skip]
  split <;> omega

theorem port_split {u : Pos} {a : Tag} {i : ℕ}
    (ha : ¬ stem u → a.slot < a.deg) (hi : i < a.deg) :
    (¬stem u ∧ i = a.slot) ∨ ∃ j < arity u a, outlet u a j = i := by
  by_cases h : stem u
  · exact .inr ⟨i,by simpa [arity,h],by simp [outlet,h]⟩
  by_cases he : i = a.slot
  · exact .inl ⟨h,he⟩
  exact .inr ⟨index a.slot i,by
    rw [arity,ite_eq_right h]
    exact mem_range.mp (index_mem (ha h) (mem_erase.mpr ⟨he,mem_range.mpr hi⟩)),
      by rw [outlet,ite_eq_right h,skip_index he]⟩

end
end Bethe.CM

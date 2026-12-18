module
public import Bethe.RawRoutes
public import Bethe.AssignWinner
public import Bethe.Code

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


def receive (a : Net c W) (i j : ℕ) := g c (a.w i j) (a.u j i)
def total (a : Net c W) (i : ℕ) := a.b i + ∑ j ∈ a.near i, a.receive i j

/-- Literal fixed point equations at one vertex, in the original indices. -/
def obey (a : Net c W) (i : ℕ) :=
  a.x i = spin c (a.total i) ∧ ∀ j ∈ a.near i, 0 ≤ a.u i j ∧
    a.u i j = a.b i + ∑ k ∈ (a.near i).erase j, a.receive i k

theorem obey_iff : a.obey i ↔ a.x i = spin c (a.total i) ∧
    ∀ j ∈ a.near i, 0 ≤ a.u i j ∧ a.u i j + a.receive i j = a.total i := by
  unfold obey total
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  refine and_congr_right fun _ => ?_
  rw [← sum_erase_add _ (a.receive i) hj,← add_assoc,add_left_inj]

theorem mpath (i : ℕ) (d : Option ℕ) (l : List ℕ) :
    MeasurableSet {a : Net c W | Reduced a.near i d l} := by
  induction l generalizing i d with
  | nil => exact ms_const True
  | cons j l ih =>
    simp only [Reduced]
    exact ((measurableSet_mem_finset j).preimage (mnear i)).inter
      ((ms_const _).inter (ih _ _))

theorem mreach (i j : ℕ) : MeasurableSet {a : Net c W | a.Reach i j} := by
  have he (a : Net c W) : a.Reach i j ↔ ∃ l, Reduced a.near i none l ∧ l.getLastD i = j :=
    ⟨reach_path,by rintro ⟨l,hl,rfl⟩;exact path_reach hl⟩
  simp only [he,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun l => (mpath _ _ _).inter (ms_const _)

theorem mreceive (i j : ℕ) : Measurable (fun a : Net c W => a.receive i j) := by
  unfold receive g
  exact ((((measurable_const.add (mw i j)).mul (mu j i).exp).add measurable_const).div
    (((mu j i).exp.add measurable_const).add (mw i j))).log

theorem mtotal (i : ℕ) : Measurable (fun a : Net c W => a.total i) :=
  (mb i).add (meas_sum (mnear i) (mreceive i))

theorem mobey (i : ℕ) : MeasurableSet {a : Net c W | a.obey i} := by
  simp only [obey_iff]
  have h : Measurable (fun a : Net c W => spin c (a.total i)) :=
    (mtotal i).exp.div ((mtotal i).exp.add measurable_const)
  refine (measurableSet_eq_fun (mx i) h).inter (ms_all fun j => ?_)
  exact ((measurableSet_mem_finset j).preimage (mnear i)).imp
    ((measurableSet_le measurable_const (mu i j)).inter
      (measurableSet_eq_fun ((mu i j).add (mreceive i j)) (mtotal i)))

def solution (r : Root c W) := ∀ j, r.1.Reach r.2 j → r.1.obey j

theorem msolution : MeasurableSet {r : Root c W | solution r} := by
  have he : {r : Root c W | solution r} =
      {r : Root c W | ∀ i j, r.2 = i → r.1.Reach i j → r.1.obey j} := by
    ext r
    exact ⟨fun h i j e => e ▸ h j, fun h j => h _ j rfl⟩
  rw [he]
  exact ms_all fun i => ms_all fun j =>
    (measurableSet_eq_fun measurable_snd measurable_const).imp
      (((mreach i j).preimage measurable_fst).imp ((mobey j).preimage measurable_fst))

/-- The nonnegative BP identities hold at all vertices of the
component with probability one. -/
def Law.BP (L : Law c W) := ∀ᵐ r ∂L.μ, solution r

end
end Bethe.Net

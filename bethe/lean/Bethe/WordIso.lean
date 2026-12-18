module
public import Bethe.WordNetwork

@[expose] public section
namespace Bethe.Tree.Numbering
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {T : Tree} {v : T.V} {l t s : List ℕ} {i j k : ℕ}


def here (T : Tree) (v : T.V) := {i | T.visits v (idx.symm i)}
def sendTo (T : Tree) (v : T.V) (i j : ℕ) := idx (turn i (T.back v i) (idx.symm j))

@[simp] theorem here_idx : idx l ∈ here T v ↔ T.visits v l := by simp [here]

theorem send_idx (T : Tree) (v : T.V) (i : ℕ) (l : List ℕ) :
    sendTo T v i (idx l) = idx (turn i (T.back v i) l) := by simp [sendTo]

theorem send_inj (T : Tree) (v : T.V) (i : ℕ) :
    Set.InjOn (sendTo T v i) (here T v) := by
  intro j hj k hk he
  have hh := congrArg (turn (T.back v i) i) (idx.injective he)
  rw [turn_back (l:=idx.symm j) (v:=v) hj,turn_back (l:=idx.symm k) (v:=v) hk] at hh
  exact idx.symm.injective hh

theorem closed (hk : k ∈ neighbors T v j) : k ∈ here T v := by
  obtain ⟨hl,i,hi,rfl⟩ := see (l:=idx.symm j) hk
  exact here_idx.mpr (step_laws hl hi).1

theorem send_row (hi : i ∈ T.ports v) (hl : T.visits v l) :
    (row T v l).image (sendTo T v i) = row T (T.move v i) (turn i (T.back v i) l) := by
  obtain ⟨hv,he⟩ := turn_visit hi hl
  rw [visible hl,visible hv,he,image_image]
  refine image_congr fun j hj => ?_
  simp only [Function.comp_apply,send_idx,turn_step hi hl hj]

theorem send_read (f : T.V → ℕ → ℝ) (hi : i ∈ T.ports v) (hk : k ∈ neighbors T v j) :
    read T v f j k = read T (T.move v i) f (sendTo T v i j) (sendTo T v i k) := by
  obtain ⟨l,rfl⟩ := idx.surjective j
  rw [near] at hk
  obtain ⟨hl,a,ha,rfl⟩ := see hk
  rw [read_idx,send_idx,send_idx,turn_step hi hl ha,read_idx,(turn_visit hi hl).2]

namespace Data
variable (A : Data T c W)

def reroot (hi : i ∈ T.ports v) : Net.Iso (A.net v) (A.net (T.move v i)) where
  dom := here T v
  e := sendTo T v i
  inj := send_inj _ _ _
  closed _ _ _ hk := closed hk
  adj j hj := by
    obtain ⟨l,rfl⟩ := idx.surjective j
    rw [send_idx,near_idx,near_idx]
    exact send_row hi (here_idx.mp hj)
  field j hj := by
    obtain ⟨l,rfl⟩ := idx.surjective j
    rw [send_idx,b_idx,b_idx,(turn_visit hi (here_idx.mp hj)).2]
  aux j hj := by
    obtain ⟨l,rfl⟩ := idx.surjective j
    rw [send_idx,x_idx,x_idx,(turn_visit hi (here_idx.mp hj)).2]
  weight _ _ _ hk := send_read _ hi hk
  msg _ _ _ hk := send_read _ hi hk

theorem reversed {f : Net.Cost c W} (hf : Net.Invariant f) (hi : i ∈ T.ports v) :
    f (A.net v) (idx []) (idx [i]) =
      f (A.net (T.move v i)) (idx [T.back v i]) (idx []) := by
  have ht : T.visits v [i] := ⟨hi,trivial⟩
  have hs : idx [] ∈ (A.reroot hi).dom := here_idx.mpr trivial
  have hj : idx [i] ∈ (A.reroot hi).dom := here_idx.mpr ht
  simpa only [reroot,send_idx,turn,ite_true] using hf (A.reroot hi) _ hs _ hj

theorem center (v : T.V) : (A.net v).near (idx []) = (T.ports v).image (fun i => idx [i]) := by
  rw [near_idx,visible (l:=[]) (T:=T) (v:=v) trivial]
  apply image_congr
  intro i _
  simp [step,itinerary,avoids]

end Data

theorem idx_inj : Function.Injective fun i => idx [i] :=
  fun _ _ h => (List.cons.inj (idx.injective h)).1

end
end Bethe.Tree.Numbering

module
public import Bethe.PortTree
public import Bethe.Routes

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


variable {l m : List ℕ} {d : Option ℕ}

theorem extend_path (hl : Reduced a.near i d l) (hj : j ∈ a.near (l.getLastD i)) :
    d = some j ∨ ∃ m, Reduced a.near i d m ∧ m.getLastD i = j := by
  induction l generalizing i d with
  | nil =>
    by_cases h : d = some j
    · exact .inl h
    · exact .inr ⟨[j],by rw [Reduced];exact ⟨hj,Ne.symm h,trivial⟩,
        by simp⟩
  | cons k l ih =>
    rw [Reduced] at hl
    rw [List.getLastD_cons] at hj
    rcases ih hl.2.2 hj with he|⟨m,hm,he⟩
    · exact .inr ⟨[],trivial,Option.some.inj he⟩
    · exact .inr ⟨k::m,by rw [Reduced];exact ⟨hl.1,hl.2.1,hm⟩,List.getLastD_cons.trans he⟩

theorem reach_path (h : a.Reach i j) :
    ∃ l, Reduced a.near i none l ∧ l.getLastD i = j := by
  induction h with
  | refl => exact ⟨[],trivial,rfl⟩
  | tail h ht ih =>
    obtain ⟨l,hl,rfl⟩ := ih
    exact (extend_path hl ht).resolve_left nofun

theorem path_reach (hl : Reduced a.near i d l) : a.Reach i (l.getLastD i) := by
  induction l generalizing i d with
  | nil => exact .refl
  | cons k l ih =>
    rw [Reduced] at hl
    rw [List.getLastD_cons]
    exact .head hl.1 (ih hl.2.2)

theorem reach_unique (h : a.Reach i j) :
    ∃! l, Reduced a.near i none l ∧ l.getLastD i = j := by
  obtain ⟨l,hl,he⟩ := reach_path h
  exact ⟨l,⟨hl,he⟩,fun m hm => a.forest _ _ _ hm.1 hl (hm.2.trans he.symm)⟩

def encode (a : Net c W) (z : Hue) (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | j::l => a.rank z i j :: a.encode z j l

theorem walk_encode (z : Hue) (hl : Reduced a.near i d l) :
    a.walk z i (a.encode z i l) = l.getLastD i := by
  induction l generalizing i d with
  | nil => rfl
  | cons j l ih =>
    rw [Reduced] at hl
    rw [encode,walk,step_rank z hl.1,List.getLastD_cons]
    exact ih hl.2.2

theorem reduced_iff (a : Net c W) (i j : ℕ) (l : List ℕ) :
    Reduced a.near i (some j) l ↔ Reduced a.near i none l ∧ Tree.avoids j l := by
  cases l <;> simp [Reduced,Tree.avoids,and_assoc,and_comm]

theorem avoids_encode (z : Hue) (hl : Reduced a.near i none l) (hj : j ∈ a.near i) :
    Tree.avoids (a.rank z i j) (a.encode z i l) ↔ Tree.avoids j l := by
  cases l with
  | nil => rfl
  | cons k l =>
    rw [Reduced] at hl
    rw [encode,Tree.avoids,Tree.avoids]
    exact not_congr ⟨a.rank_inj z i hl.1 hj,congrArg _⟩

namespace Law
variable (L : Law c W) {z : Hue}

theorem visit_rank (z : Hue) (hj : j ∈ a.near i) (l : List ℕ) :
    L.tree.visits (a.seen z i) (a.rank z i j :: l) ↔
      L.tree.visits (a.seen z j) l ∧ Tree.avoids (a.rank z j i) l := by
  erw [Tree.visit_cons,and_iff_right (show a.rank z i j ∈ L.tree.ports (a.seen z i) from port z hj)]
  change L.tree.visits ((a.seen z i).shift (a.rank z i j)) _ ∧
    Tree.avoids (a.back z i (a.rank z i j)) _ ↔ _
  rw [State.step_to z hj,back_rank z hj]

theorem visit_encode (z : Hue) (hl : Reduced a.near i none l) :
    L.tree.visits (a.seen z i) (a.encode z i l) := by
  induction l generalizing i with
  | nil => exact trivial
  | cons j l ih =>
    rw [Reduced,reduced_iff] at hl
    rw [encode,L.visit_rank z hl.1,avoids_encode z hl.2.2.1 (a.sym _ _ hl.1)]
    exact ⟨ih hl.2.2.1,hl.2.2.2⟩

theorem visit_decode (hl : L.tree.visits (a.seen z i) l) :
    ∃ m, Reduced a.near i none m ∧ l = a.encode z i m := by
  induction l generalizing i with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons p l ih =>
    have hp : p ∈ a.ports z i := ((L.tree.visit_cons _ _ _).mp hl).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    rw [L.visit_rank z hj] at hl
    obtain ⟨m,hm,rfl⟩ := ih hl.1
    refine ⟨j::m,?_,rfl⟩
    rw [Reduced,reduced_iff]
    exact ⟨hj,nofun,hm,(avoids_encode z hm (a.sym _ _ hj)).mp hl.2⟩

theorem arrival (a : Net c W) (z : Hue) (i : ℕ) (l : List ℕ) :
    L.tree.arrival (a.seen z i) l = a.seen z (a.walk z i l) := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih => exact ih _

/-- Each vertex in the unnumbered component occurs exactly once in the
port-tree realization. No covering multiplicity is implicit. -/
def component (a : Net c W) (z : Hue) (i : ℕ) :
    L.tree.Vertex (a.seen z i) ≃ {j // a.Reach i j} := by
  have hr (v : L.tree.Vertex (a.seen z i)) : a.Reach i (a.walk z i v.val) := by
    obtain ⟨m,hm,he⟩ := L.visit_decode (a:=a) (i:=i) (z:=z) v.property
    rw [he,walk_encode z hm]
    exact path_reach hm
  refine Equiv.ofBijective (fun v => ⟨_,hr v⟩) ⟨?_,?_⟩
  · intro l t h
    obtain ⟨m,hm,he⟩ := L.visit_decode (a:=a) (i:=i) (z:=z) l.property
    obtain ⟨n,hn,hf⟩ := L.visit_decode (a:=a) (i:=i) (z:=z) t.property
    have hh : a.walk z i l.val = a.walk z i t.val := congrArg Subtype.val h
    rw [he,hf,walk_encode z hm,walk_encode z hn] at hh
    exact Subtype.ext (he.trans ((congrArg (a.encode z i) (a.forest i m n hm hn hh)).trans hf.symm))
  intro j
  obtain ⟨m,hm,he⟩ := reach_path j.property
  exact ⟨⟨a.encode z i m,L.visit_encode z hm⟩,Subtype.ext ((walk_encode z hm).trans he)⟩

theorem reach_ae {P : L.tree.V → Prop} (hp : ∀ᵐ v ∂L.tree.μ, P v) :
    ∀ᵐ r ∂L.μ, ∃ z, ∀ j, r.1.Reach r.2 j → P (r.1.seen z j) := by
  have h := L.sample.quasiMeasurePreserving.ae (L.tree.ae_arrival hp)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with r hr
  obtain ⟨z,hz⟩ := hr.exists
  refine ⟨z,fun j hj => ?_⟩
  obtain ⟨l,hl,he⟩ := reach_path hj
  have hh : P (L.tree.arrival (r.1.seen z r.2) (r.1.encode z r.2 l)) :=
    hz _ (L.visit_encode z hl)
  rw [L.arrival,walk_encode z hl,he] at hh
  exact hh

end Law
end
end Bethe.Net

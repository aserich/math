module
public import Bethe.PortStep

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


variable {z y : Hue}

abbrev Mark := ℝ × ℝ × Finset ℕ × (ℕ → ℕ × ℝ)
def data (a : Net c W) (z : Hue) (i : ℕ) : Mark :=
  (a.b i,a.x i,a.ports z i,fun p => (a.back z i p,a.weight z i p))

def walk (a : Net c W) (z : Hue) (i : ℕ) : List ℕ → ℕ
  | [] => i
  | p::l => walk a z (a.step z i p) l

def view (a : Net c W) (z : Hue) (i : ℕ) (l : List ℕ) := a.data z (a.walk z i l)

/-- Forget the enumeration and the numeric priorities. Keep the port
structure and the decorated tree observed along all walks. -/
abbrev State (c W : ℝ) :=
  {v : List ℕ → Mark // ∃ (a : Net c W) (z : Hue) (i : ℕ), v = a.view z i}

def seen (a : Net c W) (z : Hue) (i : ℕ) : State c W :=
  ⟨a.view z i,a,z,i,rfl⟩

theorem Iso.equal (E : Iso a b) (hz : Function.Injective z) (hy : Function.Injective y)
    (h : ∀ t ∈ E.dom, z t = y (E.e t)) (hi : i ∈ E.dom) :
    a.seen z i = b.seen y (E.e i) := by
  apply Subtype.ext
  funext l
  change a.view z i l = b.view y (E.e i) l
  induction l generalizing i with
  | nil =>
    change a.data z i = b.data y (E.e i)
    refine Prod.ext (E.field _ hi) (Prod.ext (E.aux _ hi) (Prod.ext (E.port_eq hz hy h hi) ?_))
    funext p
    have hh := (E.match_port hz hy h hi p).2.2
    exact Prod.ext hh.1 hh.2
  | cons p l ih =>
    obtain ⟨hm,he,_⟩ := E.match_port hz hy h hi p
    change a.view z (a.step z i p) l = b.view y (b.step y (E.e i) p) l
    rw [← he]
    exact ih hm

theorem mdata (i : ℕ) : Measurable fun v : Net c W × Hue => v.1.data v.2 i :=
  ((mb i).comp measurable_fst).prodMk (((mx i).comp measurable_fst).prodMk
    ((mports i).prodMk (Measurable.of_eval (fun p => (mback i p).prodMk (mweight i p)))))

theorem mwalk (i : ℕ) (l : List ℕ) :
    Measurable fun v : Net c W × Hue => v.1.walk v.2 i l := by
  induction l generalizing i with
  | nil => exact measurable_const
  | cons p l ih =>
    exact meas_select (f:=fun v j => v.1.walk v.2 j l) ih (mstep i p)

theorem mseen (i : ℕ) : Measurable fun v : Net c W × Hue => v.1.seen v.2 i :=
  Measurable.subtype_mk (Measurable.of_eval (fun l =>
    meas_select (f:=fun v j => v.1.data v.2 j) mdata (mwalk i l)))

namespace State

def shift (v : State c W) (p : ℕ) : State c W :=
  ⟨fun l => v.val (p::l), by
    obtain ⟨a,z,i,h⟩ := v.property
    rw [h]
    exact ⟨a,z,a.step z i p,rfl⟩⟩

def shade (v : State c W) := (v.val []).2.1
def field (v : State c W) := (v.val []).1
def links (v : State c W) := (v.val []).2.2.1
def undo (v : State c W) (p : ℕ) := ((v.val []).2.2.2 p).1
def bond (v : State c W) (p : ℕ) := ((v.val []).2.2.2 p).2

theorem mshift (p : ℕ) : Measurable fun v : State c W => v.shift p :=
  by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro l
    exact (measurable_pi_apply (p::l)).comp measurable_subtype_coe

theorem mhead : Measurable fun v : State c W => v.val [] :=
  (measurable_pi_apply []).comp measurable_subtype_coe
theorem mshade : Measurable (shade (c:=c) (W:=W)) := mhead.snd.fst
theorem mfield : Measurable (field (c:=c) (W:=W)) := mhead.fst
theorem mlinks : Measurable (links (c:=c) (W:=W)) := mhead.snd.snd.fst
theorem mundo (p : ℕ) : Measurable fun v : State c W => v.undo p :=
  ((measurable_pi_apply p).comp mhead.snd.snd.snd).fst
theorem mbond (p : ℕ) : Measurable fun v : State c W => v.bond p :=
  ((measurable_pi_apply p).comp mhead.snd.snd.snd).snd

theorem comeFrom (v : State c W) : ∃ (a : Net c W) (z : Hue) (i : ℕ), v = a.seen z i := by
  obtain ⟨a,z,i,h⟩ := v.property
  exact ⟨_,_,_,Subtype.ext h⟩

theorem basics (v : State c W) (p : ℕ) :
    v.field ∈ Set.Icc 0 W ∧ v.bond p ∈ Set.Icc 0 W ∧ Allowed c v.shade := by
  obtain ⟨a,z,i,rfl⟩ := v.comeFrom
  refine ⟨a.hb _,?_,a.hx _⟩
  change a.weight z i p ∈ _
  unfold weight
  split
  · exact a.hw _ _
  · exact ⟨le_rfl,(a.hb i).1.trans (a.hb i).2⟩

theorem step_to (z : Hue) (hj : j ∈ a.near i) :
    (a.seen z i).shift (a.rank z i j) = a.seen z j := by
  change a.seen z (a.step z i (a.rank z i j)) = _
  rw [step_rank z hj]

theorem returns (v : State c W) (p : ℕ) (hp : p ∈ v.links) :
    v.undo p ∈ (v.shift p).links ∧ (v.shift p).shift (v.undo p) = v ∧
    (v.shift p).undo (v.undo p) = p ∧ (v.shift p).bond (v.undo p) = v.bond p := by
  obtain ⟨a,z,i,rfl⟩ := v.comeFrom
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (show p ∈ a.ports z i from hp)
  rw [step_to z hj,show (a.seen z i).undo (a.rank z i j) = a.rank z j i from back_rank z hj]
  have hi := a.sym _ _ hj
  exact ⟨port z hi,step_to z hi,back_rank z hi,
    (weight_rank z hi).trans ((a.flip _ _ hi).trans (weight_rank z hj).symm)⟩

end State
end
end Bethe.Net

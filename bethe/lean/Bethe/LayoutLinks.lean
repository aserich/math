module
public import Bethe.SampleDraw

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

namespace Config.Wire
variable {C : Config} (σ : C.Wire)

theorem links {e : C.E} {x y : C.V} (h : σ.graph.link e x y) :
    ∃ s : C.Stub, σ.edge s = e ∧ s.1 = x ∧ (σ.mate s).1 = y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨σ.put (e,true),?_,rfl,?_⟩
    · rw [edge,σ.put.symm_apply_apply]
    rw [mate,σ.put.symm_apply_apply];rfl
  refine ⟨σ.put (e,false),?_,rfl,?_⟩
  · rw [edge,σ.put.symm_apply_apply]
  rw [mate,σ.put.symm_apply_apply];rfl

end Config.Wire

namespace Layout
variable {r : ℕ} {A : Pattern r} {C : Config} (X : Layout A C) {W c : ℝ} {D : Data W} {P : Paint}

variable {σ : C.Wire}

theorem pins {v : A.Node} {s : C.Stub} (hs : s.1 = X.loc v) :
    ∃ (i : ℕ) (h : i < A.deg v), s = X.pin v i h := by
  obtain ⟨a,j⟩ := s
  change a = X.loc v at hs
  subst a
  exact ⟨_,j.isLt.trans_eq (X.degree v),rfl⟩

theorem link (h : X.request.holds σ) {v : A.Node} (hv : depth v.val < r) {e : C.E} {y : C.V}
    (he : σ.graph.link e (X.loc v) y) :
    ∃ f : A.Link, σ.edge (X.request.a f) = e ∧
      (f.val = v ∧ X.loc (A.fromNode f) = y ∨ A.fromNode f = v ∧ X.loc f.val = y) := by
  obtain ⟨s,hs,hv',hy⟩ := σ.links he
  obtain ⟨i,hi,rfl⟩ := X.pins hv'
  rcases A.incident hv hi with ⟨f,rfl,rfl⟩|⟨f,rfl,rfl⟩
  · have hm : σ.mate (X.request.b f) = X.request.a f := by rw [← h f,σ.mate_mate]
    change σ.edge (X.request.b f) = e at hs
    change (σ.mate (X.request.b f)).1 = y at hy
    rw [hm] at hy
    rw [← h f,σ.edge_mate] at hs
    exact ⟨f,hs,.inl ⟨rfl,hy⟩⟩
  change (σ.mate (X.request.a f)).1 = y at hy
  rw [h f] at hy
  exact ⟨f,hs,.inr ⟨rfl,hy⟩⟩

theorem near (h : X.request.holds σ) (b : Bool) {k : ℕ} {y : C.V}
    (hy : σ.graph.close (X.start b) k y) (hk : k ≤ r) :
    ∃ v : A.Node, X.loc v = y ∧ depth v.val ≤ k := by
  induction hy with
  | self k => exact ⟨A.base b,rfl,Nat.zero_le k⟩
  | @hop k x y _ hh ih =>
    obtain ⟨v,rfl,hv⟩ := ih (by omega)
    obtain ⟨e,he⟩ := hh
    obtain ⟨f,_,hl⟩ := X.link h (v:=v) (by omega) he
    have hd := A.deeper f
    rcases hl with ⟨rfl,hx⟩|⟨rfl,hx⟩
    · exact ⟨_,hx,by omega⟩
    exact ⟨_,hx,by omega⟩

end Layout
end
end Bethe.CM

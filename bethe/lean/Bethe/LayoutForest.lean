module
public import Bethe.LayoutLinks
public import Bethe.EnvDraw
public import Bethe.CylinderLaw

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

namespace Layout
variable {r : ℕ} {A : Pattern r} {C : Config} (X : Layout A C) {W c : ℝ} {D : Data W} {P : Paint}

variable {σ : C.Wire}

/-- All internal edges point to distinct children, and the shallowest
vertex in any nonempty induced subgraph cannot be one of them. -/
theorem forest (h : X.request.holds σ) (b : Bool) {k : ℕ} (hk : k < r) :
    σ.graph.Forest (σ.graph.ball (X.start b) k) := by
  intro T ht hn
  let U := univ.filter (fun v : A.Node => X.loc v ∈ T)
  let L := univ.filter (fun e : A.Link => X.loc e.val ∈ T ∧ X.loc (A.fromNode e) ∈ T)
  have he {v} (hv : v ∈ T) := X.near h b (Graph.mem_ball.mp (ht hv)) hk.le
  have hn' : U.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨v,rfl,_⟩ := he hx
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_min_image U (fun v => depth v.val) hn'
  have hu : X.loc v ∈ T := (mem_filter.mp hv).2
  have hL : σ.graph.inner T ⊆ L.image (fun e => σ.edge (X.request.a e)) := by
    intro e ha
    obtain ⟨hl,hr⟩ := Graph.mem_inner.mp ha
    obtain ⟨w,hw,hd⟩ := he hl
    have hh : σ.graph.link e (X.loc w) (σ.graph.right e) := .inl ⟨hw.symm,rfl⟩
    obtain ⟨f,hf,hs⟩ := X.link h (hd.trans_lt hk) hh
    refine mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,hf⟩
    rcases hs with ⟨rfl,hy⟩|⟨rfl,hy⟩
    · exact ⟨hw.symm ▸ hl,hy.symm ▸ hr⟩
    exact ⟨hy.symm ▸ hr,hw.symm ▸ hl⟩
  have hb : L.card ≤ (T.erase (X.loc v)).card := by
    refine card_le_card_of_injOn (fun e => X.loc e.val) ?_
      (fun _ _ _ _ he => Subtype.ext (X.inj he))
    intro e he
    obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
    refine mem_erase.mpr ⟨fun h₀ => ?_,hl⟩
    have hh := hm (A.fromNode e) (mem_filter.mpr ⟨mem_univ _,hr⟩)
    have hd := A.deeper e
    rw [← X.inj h₀] at hh
    omega
  exact ((card_le_card hL).trans (card_image_le.trans hb)).trans_lt (card_erase_lt_of_mem hu)

end Layout

namespace Pattern
variable {C : Config} {W c : ℝ} {D : Data W} {P : Paint}

variable {r : ℕ} {A : Pattern r}

theorem agrees (D : Data W) [D.Positive] (hc : 0 < c) {y : Env W} {z : C.Pair W}
    (hy : y ∈ A.cylinder P W) (hz : z ∈ A.occurs P C W) {k : ℕ} (hk : k < r) (b : Bool) :
    ¬ z.1.1.graph.Bad k (z.2 b) ∧
    C.see hc P k (z.2 b) z.1 = D.limitTree.code P k (Env.view D y b) := by
  obtain ⟨X,hx⟩ := Set.mem_iUnion.mp hz
  have he := (X.draw hc hx).code (draw D hy) (A.base b) k (by
    change 0+k ≤ r;omega)
  change C.see hc P k (X.start b) z.1 =
    D.limitTree.code P k (Env.walk D P y (top b)) at he
  rw [Env.walk_top] at he
  rw [hx.2.2.2]
  exact ⟨not_not.mpr (X.forest hx.1 b hk),he⟩

end Pattern
end
end Bethe.CM

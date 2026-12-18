module
public import Bethe.PaletteEdge

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
variable {G : Graph} {X : Type} [Fintype X] [DecidableEq X]

def full (X : Type) [Fintype X] [DecidableEq X] (M : Model G) :=
  {z : ℝ | ∃ (p : G.V → Option X → ℝ) (r : G.E → Option X × Option X → ℝ),
    Trial G p r ∧ score M none p r = z}

theorem finite (M : Model G) (hd : (Fintype.card X:ℝ) = M.c) :
    IsGreatest (full X M) M.bethe := by
  constructor
  · obtain ⟨x,hx,he⟩ := M.maximum
    let t e := send M.c (M.w e) (x (G.left e)) (x (G.right e))
    let s e := send M.c (M.w e) (x (G.right e)) (x (G.left e))
    have hf e : Fit M.c (M.w e) (x (G.left e)) (x (G.right e)) (t e) (s e) :=
      send_fit M.hc (M.hw e) ((hx _).unit M.hc) ((hx _).unit M.hc)
    refine ⟨fun i => spread M.c (x i),fun e => table M.c (M.w e) (t e) (s e),
      ⟨⟨fun _ => spread_sum M.hc hd _,fun e => (row_table M.hc hd (M.hw e) (hf e)).symm,
        fun e => (col_table M.hc hd (M.hw e) (hf e)).symm⟩,
        fun i => spread_nn M.hc ((hx i).unit M.hc),
        fun e => table_nn M.hc (M.hw e) (hf e).hu (hf e).hv⟩,?_⟩
    simp only [score,site_spread M.hc hd,edge_table M.hc hd (M.hw _) (hf _)]
    exact he
  · rintro z ⟨p,r,h,rfl⟩
    exact upper M none (by simp [hd]) h
end
end Bethe.PaletteCount

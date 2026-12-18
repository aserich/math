module
public import Bethe.LocalCover

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology Graph
open scoped Classical

namespace Graph.Cover
variable {H G : Graph} {m : ℕ} (C : Cover H G m)

def pull (M : Model G) : Model H where
  c := M.c
  b := M.b ∘ C.vertex
  w := M.w ∘ C.edge
  hc := M.hc
  hb := fun v => M.hb (C.vertex v)
  hw := fun e => M.hw (C.edge e)

variable [NeZero m]

def projection (σ : G.Sheets m) : Cover (G.lift σ) G m where
  vertex := Prod.fst
  dart := projectDart σ
  flip := fun _ => rfl
  source := src_project σ
  unique := by
    intro v d hd
    let i := (liftPort σ v).symm ⟨d,hd⟩
    have hi : liftPort σ v i = ⟨d,hd⟩ := Equiv.apply_symm_apply _ _
    refine ⟨i.val,⟨i.property,congrArg Subtype.val hi⟩,?_⟩
    rintro z ⟨hz,he⟩
    have hz' : liftPort σ v ⟨z,hz⟩ = liftPort σ v i := by
      rw [hi];exact Subtype.ext he
    exact congrArg Subtype.val ((liftPort σ v).injective hz')
  sheets := by
    intro i
    let e : {v : G.V × Fin m // v.1 = i} ≃ Fin m :=
      ⟨fun v => v.val.2,fun k => ⟨(i,k),rfl⟩,fun v => Subtype.ext (Prod.ext v.property.symm rfl),
       fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin m)

theorem is_lift (M : Model G) :
    (C.pull M).pressure = (M.lifted C.permutations).pressure ∧
    (C.pull M).bethe = (M.lifted C.permutations).bethe :=
  ⟨C.relabel.pressure M.c (M.b ∘ Prod.fst) (M.w ∘ Prod.fst),
    C.relabel.bethe M.hc (M.b ∘ Prod.fst)
      (w:=M.w ∘ Prod.fst) (fun e => M.hw e.1)⟩

theorem inequalities (M : Model G) :
    M.bethe = (C.pull M).bethe ∧ (C.pull M).bethe ≤ (C.pull M).pressure ∧
      (C.pull M).pressure ≤ M.pressure := by
  obtain ⟨hp,hb⟩ := C.is_lift M
  exact ⟨(hb.trans (M.lift_value _)).symm,(C.pull M).lower_bound,
    hp.trans_le (cover_upper _ M.hc M.hb M.hw)⟩

end Graph.Cover

namespace Model
variable {G : Graph} (M : Model G)

/-- Pressures of all covers with a fixed number of sheets throughout
the base graph. The vertex and dart projection maps are part of the data. -/
def allCovers := {x | ∃ (H : Graph) (n : ℕ) (C : Cover H G (n+1)), (C.pull M).pressure = x}

theorem cover_presentations : M.allCovers = M.covers := by
  ext x
  constructor
  · rintro ⟨H,n,C,rfl⟩
    exact ⟨n,C.permutations,(C.is_lift M).1.symm⟩
  rintro ⟨n,σ,rfl⟩
  exact ⟨_,n,Cover.projection σ,rfl⟩

/-- Corollary 1a, without any coordinates on the fibres. -/
theorem all_covers :
    M.bethe ≤ M.pressure ∧ M.bethe = sInf M.allCovers ∧
    Tendsto M.L1 atTop (𝓝 0) ∧ ∀ δ : ℝ, 0 < δ → Tendsto (M.tailProb δ) atTop (𝓝 0) := by
  rw [cover_presentations]
  exact M.finite_covers

end Model
end
end Bethe

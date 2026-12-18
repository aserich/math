module
public import Bethe.FiveExtinct
public import Bethe.FiveTriple
public import Bethe.Unroll

@[expose] public section
namespace Bethe.Five
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree Labels
variable {T : Tree} {v : T.V} {i j n : ℕ}


/-- Four subdivided loops, or three loops and a cycle of length five.
The last five edges of the second graph are the long cycle. -/
abbrev base (second : Bool) : Graph where
  V := Fin 5
  E := Fin 8
  left e := if second then ⟨e.val-3,by omega⟩ else 0
  right e := if second then ⟨(e.val-2)%5,by omega⟩ else ⟨e.val%4+1,by omega⟩

abbrev model (second : Bool) : Model (base second) where
  c := 1/2
  b _ := 0
  w _ := 3/4
  hc := hc
  hb _ := le_rfl
  hw _ := by norm_num

abbrev world (second : Bool) := (model second).unroll

def degrees (v : Fin 5) : ℕ := if v = 0 then 8 else 2

theorem degree_base (b : Bool) (x : Fin 5) : (base b).degree x = degrees x := by
  have he : ∀ b : Bool, ∀ x : Fin 5,
      (∑ e : Fin 8, ((if (base b).left e = x then (1:ℕ) else 0) +
        (if (base b).right e = x then 1 else 0))) = degrees x := by decide
  refine Eq.trans ?_ (he b x)
  apply sum_congr rfl
  intro e _
  unfold Graph.inc
  split_ifs <;> rfl

theorem degree (b : Bool) (x : Fin 5) : (world b).degree x = degrees x :=
  ((model b).unroll_degree x).trans (degree_base b x)

theorem weight (b : Bool) : uniform (world b) := by
  intro u i h
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  exact (model b).portWeight_num z

theorem marks (b : Bool) : (world b).Bounded (3/4) :=
  (model b).unroll_bounded ⟨by norm_num,fun _ => by norm_num [model],fun _ => le_rfl⟩

theorem base_cross : ∀ z : (base false).Dart,
    (degrees ((base false).src z)-1)*(degrees ((base false).dst z)-1) = 7 := by
  change ∀ z : Fin 8 × Bool, _
  decide

theorem alternation : alternate (world false) := by
  intro u i h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  have he : (base false).src z = u := Graph.mem_ports.mp hz
  change ((world false).degree u-1) *
    ((world false).degree ((base false).stepTo u (number z))-1) = _
  rw [← he,Graph.stepTo_num,degree,degree]
  exact base_cross z

theorem short_edges : 6 ≤ (loops (world true) (0 : Fin 5)).card := by
  let f (z : Fin 3 × Bool) : (base true).Dart := (⟨z.1,by omega⟩,z.2)
  have hi : Function.Injective f := by
    intro x y he
    exact Prod.ext (Fin.ext (congrArg (Fin.val (n:=8)) (Prod.mk.inj he).1)) (Prod.mk.inj he).2
  have he : ∀ z, (base true).src (f z) = 0 ∧ (base true).dst (f z) = 0 := by decide
  let s := univ.image (number ∘ f)
  have hh : s.card = 6 := by simp [s,card_image_of_injective _ (number_inj.comp hi)]
  refine hh.symm.trans_le (card_le_card ?_)
  intro k hk
  obtain ⟨z,_,rfl⟩ := mem_image.mp hk
  erw [loops,mem_filter]
  exact ⟨((base true).num_port _ _).mpr (he z).1,
    ((base true).stepTo_num _ _).trans (he z).2⟩

end
end Bethe.Five

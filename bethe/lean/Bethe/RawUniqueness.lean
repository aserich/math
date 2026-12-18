module
public import Bethe.RawFields

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


variable {L M : Law c W} {t d : ℝ} {E : Set (Root c W)}

def nodes (a : Net c W) : Net c W := {a with u := fun _ _ => 0}

/-- Every invariant event in the entire rooted tree carrying b,w,x.
The extra directed messages are immaterial. -/
def VertexEvent (E : Set (Root c W)) :=
  ∀ {a b : Net c W} (e : Iso a.nodes b.nodes), ∀ i ∈ e.dom, ((a,i) ∈ E ↔ (b,e.e i) ∈ E)

theorem Assign.pull (X : Assign c W) (hc : 0 < c) (he : VertexEvent E) :
    RootEvent hc (X.decorate ⁻¹' E) := by
  intro a b e i hi
  have hh (j : ℕ) (hj : j ∈ e.dom) : X.val a j = X.val b (e.e j) := by
    refine X.agree fun P r => ?_
    exact (same_code (a:=a) (b:=plain hc a) rfl rfl rfl P r j).trans
      ((e.code_eq P r hj).trans (same_code (a:=plain hc b) (b:=b) rfl rfl rfl P r _))
  let g : Iso (X.put a).nodes (X.put b).nodes :=
    ⟨e.dom,e.e,e.inj,e.closed,e.adj,e.field,hh,e.weight,fun _ _ _ _ => rfl⟩
  exact he g i hi

def Recorded (L : Law c W) (X : Assign c W) :=
  ∀ᵐ r ∂L.μ, ∀ j, r.1.Reach r.2 j → r.1.x j = X.val r.1 j

theorem Recorded.pull {X : Assign c W} (hr : Recorded L X) (he : VertexEvent E) :
    L.μ E = L.μ (X.decorate ⁻¹' E) := by
  apply measure_congr
  filter_upwards [hr] with r h
  let g : Iso r.1.nodes (X.put r.1).nodes :=
    { dom := {j | r.1.Reach r.2 j}
      e := id
      inj := Function.injective_id.injOn
      closed := fun _ hi _ hj => Relation.ReflTransGen.tail hi hj
      adj := fun _ _ => image_id
      field := fun _ _ => rfl
      aux := h
      weight := fun _ _ _ _ => rfl
      msg := fun _ _ _ _ => rfl }
  exact he g _ Relation.ReflTransGen.refl

theorem Law.chosen_agree (L M : Law c W) (F : ℕ → Tree.Rule c)
    (a : Net c W) (z : Hue) (i : ℕ) :
    Tree.Rule.limit F M.tree (a.seen z i) = (L.choose F).val a i := by
  have hh (n : ℕ) : (F n).run M.tree (a.seen z i) = (F n).run L.tree (a.seen 0 i) :=
    (F n).agree ((M.code_eq _ _ _ _ _).symm.trans (L.code_eq _ _ _ _ _))
  change Tree.Rule.limit F M.tree (a.seen z i) = Tree.Rule.limit F L.tree (a.seen 0 i)
  unfold Tree.Rule.limit Tree.upper Tree.tops
  apply iInf_congr
  intro r
  apply iSup_congr
  intro k
  induction k generalizing r with
  | zero => exact hh _
  | succ k ih => exact congrArg₂ (· ⊔ ·) (hh r) (ih (r+1))

theorem Law.unique_assignment (L : Law c W) (hc : 0 < c) (ht : 0 < t)
    (hd : HasDerivAt L.curve d t) :
    ∃ X : Assign c W, ∀ M : Law c W, L.Same M →
      M.tilted t = (L.curve t : EReal) → Recorded M X := by
  rw [L.curve_eq hc] at hd
  obtain ⟨F,hF⟩ := Tree.unique_at hc L.bounded ht hd
  refine ⟨L.choose F,fun M hm he => ?_⟩
  have hs := (L.same_iff _).mp hm
  rw [M.tilted_eq hc ht.le,L.curve_eq hc,hs.curve,Tree.curve_field _ _ ht.le] at he
  have hu := (hF M.tree hs M.bounded).2 State.shade
    ((Tree.on_iff ht.le).mpr (((M.shade.field ht.le).extended_max hc
      (M.tree.field_bounded M.bounded ht.le)).mp he))
  filter_upwards [M.reach_ae hu] with r h
  obtain ⟨z,hz⟩ := h
  exact fun j hj => (hz j hj).trans (L.chosen_agree M F r.1 z j)

/-- Equality of probabilities on every invariant Borel event in the
entire decorated component of the root. -/
theorem Law.unique_law (hc : 0 < c) (ht : 0 < t) (hd : HasDerivAt L.curve d t)
    (h : L.Same M) (hL : L.tilted t = (L.curve t : EReal))
    (hM : M.tilted t = (L.curve t : EReal)) (hm : MeasurableSet E) (he : VertexEvent E) :
    L.μ E = M.μ E := by
  obtain ⟨X,hX⟩ := L.unique_assignment hc ht hd
  have ha := hX L ((L.same_iff L).mpr (.refl _)) hL
  rw [ha.pull he,(hX M h hM).pull he]
  exact h.prob (hm.preimage (X.mdecorate hc)) (X.pull hc he)

end
end Bethe.Net

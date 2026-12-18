module
public import Bethe.OrderRead

@[expose] public section
namespace Bethe.OrderBall
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

variable {T S : Tree} {X : T.Decor} {Y : S.Decor} {a : T.V} {b : S.V}
  {i j r k : ℕ} {D : Scope} {τ : ℝ}

section
variable {U : T.Ink} {V : S.Ink}

def align (U : T.Ink) (V : S.Ink) (r : ℕ) (a : T.V) (b : S.V) (i j : ℕ) :=
  U.node r a = V.node r b ∧ U.node r (T.move a i) = V.node r (S.move b j)

theorem align_parts (hi : i ∈ T.ports a) (hj : j ∈ S.ports b)
    (he : U.edge a i = V.edge b j) :
    align U V r a b i j ↔ U.stem r a i = V.stem r b j ∧
      U.stem r (T.move a i) (T.back a i) = V.stem r (S.move b j) (S.back b j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    constructor
    · intro h
      have hl := Tree.Ink.smaller h.1 (Nat.le_succ r)
      have hr := Tree.Ink.smaller h.2 (Nat.le_succ r)
      exact ⟨(Tree.Ink.stem_iff (r:=r+1) ⟨iff_of_true hi hj,fun _ => ⟨he,hr⟩⟩).mpr h.1,
        (Tree.Ink.stem_iff (r:=r+1) (Tree.Ink.Back.next hi hj he hl)).mpr h.2⟩
    rintro ⟨hl,hr⟩
    have hh := ih.mpr ⟨Tree.Ink.stem_smaller hl (Nat.le_succ r),
      Tree.Ink.stem_smaller hr (Nat.le_succ r)⟩
    exact ⟨(Tree.Ink.stem_iff (r:=r+1) ⟨iff_of_true hi hj,fun _ => ⟨he,hh.2⟩⟩).mp hl,
      (Tree.Ink.stem_iff (r:=r+1) (Tree.Ink.Back.next hi hj he hh.1)).mp hr⟩

theorem swap_parts (hi : i ∈ T.ports a) (hj : j ∈ S.ports b)
    (he : U.edge a i = V.edge b j) :
    (U.node r a = V.node r (S.move b j) ∧ U.node r (T.move a i) = V.node r b) ↔
      U.stem r a i = V.stem r (S.move b j) (S.back b j) ∧
      U.stem r (T.move a i) (T.back a i) = V.stem r b j := by
  have ht := align_parts (r:=r) hi (S.incidence _ _ hj) (he.trans (V.reverse _ _ hj).symm)
  rw [align,S.reverse _ _ hj,S.twice _ _ hj] at ht
  exact ht

end

theorem observe_of_view (hi : i ∈ T.ports a) (hj : j ∈ S.ports b)
    (h : D.view X r a i = D.view Y r b j) :
    observe D r (input X a i) = observe D r (input Y b j) := by
  have he := (Tree.Ink.face_iff.mp h).1
  obtain ⟨ha,hb⟩ := Tree.Ink.face_iff.mp (D.view_iff.mp h).2
  refine observe_iff.mpr ⟨he,?_⟩
  rcases hb with g|g
  · have hh := (align_parts hi hj ha).mp g
    exact .inl ⟨record_of_stem hh.1,record_of_stem hh.2⟩
  have hh := (swap_parts hi hj ha).mp g
  exact .inr ⟨record_of_stem hh.1,record_of_stem hh.2⟩

theorem view_of_observe (hi : i ∈ T.ports a) (hj : j ∈ S.ports b)
    (h : observe D (r+1) (input X a i) = observe D (r+1) (input Y b j)) :
    D.view X r a i = D.view Y r b j := by
  obtain ⟨he,hb⟩ := observe_iff.mp h
  have ht : D.bin (X.tag a i).1 = D.bin (Y.tag b j).1 := tag_bin he
  have hd : (D.scene X (D.bin (X.tag a i).1)).edge a i =
      (D.scene Y (D.bin (X.tag a i).1)).edge b j := by
    refine he.trans ?_
    exact congrArg (fun n => D.tag n (D.P.mark (S.w b j)) (Y.tag b j)) ht.symm
  refine D.view_iff.mpr ⟨ht,Tree.Ink.face_iff.mpr ⟨hd,?_⟩⟩
  rcases hb with ⟨p,q⟩|⟨p,q⟩
  · exact .inl ((align_parts hi hj hd).mpr ⟨stem_of_record hi hj p,
      stem_of_record (T.incidence _ _ hi) (S.incidence _ _ hj) q⟩)
  exact .inr ((swap_parts hi hj hd).mpr ⟨stem_of_record hi (S.incidence _ _ hj) p,
    stem_of_record (T.incidence _ _ hi) hj q⟩)

end
end Bethe.OrderBall

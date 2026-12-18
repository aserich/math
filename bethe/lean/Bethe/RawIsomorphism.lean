module
public import Bethe.RawMatch

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {D : Lens W} {l m : List ℕ} {u : Option ℕ}


namespace Link
variable (s : Link D a b)

/-- A further step either cancels the last edge of the reduced path
or extends it. In both cases its counterpart is forced by the local
bijection at the endpoint. -/
theorem follow (hl : Reduced a.near s.x u l) (hj : j ∈ a.near (s.along l).x) :
    (l = [] ∧ u = some j) ∨ ∃ m, Reduced a.near s.x u m ∧
      (s.along m).x = j ∧ (s.along m).y = (s.along l).sends j := by
  induction l generalizing s u with
  | nil =>
    by_cases h : u = some j
    · exact .inl ⟨rfl,h⟩
    change j ∈ a.near s.x at hj
    exact .inr ⟨[j],by rw [Reduced];exact ⟨hj,Ne.symm h,trivial⟩,
      (s.step_ok hj).1,(s.step_ok hj).2.1⟩
  | cons k l ih =>
    rw [Reduced] at hl
    have hk := s.step_ok hl.1
    rw [along] at hj ⊢
    have ht : Reduced a.near (s.step k).x (some s.x) l := by rw [hk.1];exact hl.2.2
    rcases ih (s.step k) ht hj with ⟨rfl,h⟩|⟨m,hm,he⟩
    · obtain rfl := Option.some.inj h
      exact .inr ⟨[],trivial,rfl,hk.2.2.symm⟩
    rw [hk.1] at hm
    exact .inr ⟨k::m,by rw [Reduced];exact ⟨hl.1,hl.2.1,hm⟩,he⟩

def atIndex (i : ℕ) :=
  if h : a.Reach s.x i then s.along (reach_path h).choose else s
def map (i : ℕ) := (s.atIndex i).y

theorem at_path (h : Reduced a.near s.x none l) : s.atIndex (l.getLastD s.x) = s.along l := by
  have hp := path_reach h
  have he := (reach_path hp).choose_spec
  rw [atIndex,dite_eq_left hp]
  exact congrArg s.along (a.forest _ _ _ he.1 h he.2)

theorem at_root : s.atIndex s.x = s := s.at_path (l:=[]) trivial

theorem at_reachable (hi : a.Reach s.x i) : (s.atIndex i).x = i := by
  obtain ⟨l,hl,rfl⟩ := reach_path hi
  rw [s.at_path hl,s.along_x hl]

theorem map_injective : Set.InjOn s.map {i | a.Reach s.x i} := by
  intro i hi j hj
  obtain ⟨l,hl,rfl⟩ := reach_path hi
  obtain ⟨m,hm,rfl⟩ := reach_path hj
  unfold map
  rw [s.at_path hl,s.at_path hm,s.along_y hl,s.along_y hm]
  intro he
  rw [s.word_inj hl hm (b.forest _ _ _ (s.reduced hl) (s.reduced hm) he)]

theorem map_adj (hi : a.Reach s.x i) (hj : j ∈ a.near i) :
    s.map j = (s.atIndex i).sends j := by
  obtain ⟨l,hl,rfl⟩ := reach_path hi
  rw [s.at_path hl]
  rw [← s.along_x hl] at hj
  obtain ⟨m,hm,h₁,h₂⟩ := (s.follow hl hj).resolve_left (fun h => nomatch h.2)
  have he : m.getLastD s.x = j := (s.along_x hm).symm.trans h₁
  exact (congrArg Link.y (show s.atIndex j = s.along m by rw [← he,s.at_path hm])).trans h₂

theorem map_near (hi : a.Reach s.x i) :
    (a.near i).image s.map = b.near (s.map i) := by
  have he := (s.atIndex i).onto
  rw [s.at_reachable hi] at he
  exact (image_congr (fun _ hj => s.map_adj hi hj)).trans he

theorem map_field (hi : a.Reach s.x i) : a.b i = b.b (s.map i) := by
  have he := Lens.field (s.atIndex i).eq
  rw [s.at_reachable hi] at he
  exact he

theorem map_weight (hi : a.Reach s.x i) (hj : j ∈ a.near i) :
    a.w i j = b.w (s.map i) (s.map j) := by
  have ht := s.at_reachable hi
  have h : j ∈ a.near (s.atIndex i).x := ht.symm ▸ hj
  have he : a.w (s.atIndex i).x j = b.w (s.map i) ((s.atIndex i).sends j) :=
    congrArg Prod.fst ((s.atIndex i).face_eq h)
  rw [ht,← s.map_adj hi hj] at he
  exact he

end Link

/-- Constant auxiliary data when the only observations are b and w. -/
def plain (hc : 0 < c) (a : Net c W) : Net c W :=
  {a with x := fun _ => 1, u := fun _ _ => 0, hx := fun _ => one_allowed hc}

theorem mplain (hc : 0 < c) : Measurable (plain (W:=W) hc) :=
  measurable (marr.fst.prodMk (marr.snd.fst.prodMk (marr.snd.snd.fst.prodMk (measurable_const (a:=(fun _ : ℕ => (1:ℝ),fun _ _ : ℕ => (0:ℝ)))))))

def Link.iso (s : Link D a b) (hc : 0 < c) : Iso (plain hc a) (plain hc b) where
  dom := {i | a.Reach s.x i}
  e := s.map
  inj := s.map_injective
  closed _ hi _ hj := Relation.ReflTransGen.tail hi hj
  adj _ hi := s.map_near hi
  field _ hi := s.map_field hi
  weight _ hi _ hj := s.map_weight hi hj
  aux _ _ := rfl
  msg _ _ _ _ := rfl

theorem Lens.signature_iso (hc : 0 < c) (hi : j ∈ a.near i) (hk : p ∈ b.near k)
    (he : D.signature ((a,i),j) = D.signature ((b,k),p)) :
    ∃ E : Iso (plain hc a) (plain hc b), i ∈ E.dom ∧ j ∈ E.dom ∧ E.e i = k ∧ E.e j = p := by
  have hs (n : ℕ) := Prod.mk.inj (number_inj (congrFun he n))
  have hr : D.profile a i = D.profile b k := funext fun n => (hs n).1
  have hh : D.face a i j = D.face b k p :=
    Prod.ext (Lens.identify (D:=D) (a.hw _ _) (b.hw _ _) (fun n => (Prod.mk.inj (hs n).2).1))
      (funext fun n => (Prod.mk.inj (hs n).2).2)
  obtain ⟨e,he,ht⟩ := Lens.pinned hr (s:=⟨_,hi⟩) (t:=⟨_,hk⟩) hh
  let s : Link D a b := ⟨i,k,hr,e,ht⟩
  refine ⟨s.iso hc,Relation.ReflTransGen.refl,Relation.ReflTransGen.single hi,
    congrArg Link.y s.at_root,?_⟩
  change s.map j = p
  have hr' : a.Reach s.x i := .refl
  rw [s.map_adj hr' hi,show s.atIndex i = s from s.at_root,s.image hi]
  exact congrArg Subtype.val he

end
end Bethe.Net

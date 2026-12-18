module
public import Bethe.RawProfile

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {D : Lens W} {l m : List ℕ} {u : Option ℕ}


/-- Two matched vertices and a bijection of their immediate
neighbourhoods matching all finite refinements simultaneously. -/
structure Link (D : Lens W) (a b : Net c W) where
  x : ℕ
  y : ℕ
  eq : D.profile a x = D.profile b y
  bij : ↥(a.near x) ≃ ↥(b.near y)
  keep : ∀ k, D.face a x k.val = D.face b y (bij k).val

namespace Link
variable (s : Link D a b)

def sends (k : ℕ) := if h : k ∈ a.near s.x then (s.bij ⟨k,h⟩).val else s.y

theorem image (hk : k ∈ a.near s.x) : s.sends k = (s.bij ⟨k,hk⟩).val := dite_eq_left hk

theorem valid (hk : k ∈ a.near s.x) : s.sends k ∈ b.near s.y :=
  (s.image hk).symm ▸ (s.bij ⟨k,hk⟩).property

theorem sends_inj (hi : i ∈ a.near s.x) (hj : j ∈ a.near s.x)
    (h : s.sends i = s.sends j) : i = j := by
  rw [s.image hi,s.image hj] at h
  exact congrArg Subtype.val (s.bij.injective (Subtype.ext h))

theorem onto : (a.near s.x).image s.sends = b.near s.y := by
  ext j
  rw [mem_image]
  refine ⟨?_,fun hj => ?_⟩
  · rintro ⟨k,hk,rfl⟩
    exact s.valid hk
  let k := s.bij.symm ⟨j,hj⟩
  exact ⟨_,k.property,(s.image k.property).trans (congrArg Subtype.val (s.bij.apply_symm_apply _))⟩

theorem face_eq (hk : k ∈ a.near s.x) : D.face a s.x k = D.face b s.y (s.sends k) := by
  rw [s.image hk]
  exact s.keep ⟨k,hk⟩

theorem extend (hk : k ∈ a.near s.x) : ∃ t : Link D a b, t.x = k ∧ t.y = s.sends k ∧
    t.sends s.x = s.y := by
  have hh := s.face_eq hk
  have hi := a.sym _ _ hk
  have hj := b.sym _ _ (s.valid hk)
  have he : D.face a k s.x = D.face b (s.sends k) s.y :=
    Prod.ext ((a.flip _ _ hi).trans ((congrArg Prod.fst hh).trans (b.flip _ _ hj).symm)) s.eq
  have ht : D.profile a k = D.profile b (s.sends k) := congrArg Prod.snd hh
  obtain ⟨e,he',hh'⟩ := Lens.pinned ht (s:=⟨_,hi⟩) (t:=⟨_,hj⟩) he
  let t : Link D a b := ⟨k,s.sends k,ht,e,hh'⟩
  exact ⟨t,rfl,rfl,(t.image hi).trans (congrArg Subtype.val he')⟩

def step (k : ℕ) : Link D a b :=
  if h : k ∈ a.near s.x then (s.extend h).choose else s

theorem step_ok (hk : k ∈ a.near s.x) :
    (s.step k).x = k ∧ (s.step k).y = s.sends k ∧ (s.step k).sends s.x = s.y := by
  rw [step,dite_eq_left hk]
  exact (s.extend hk).choose_spec

def along (s : Link D a b) : List ℕ → Link D a b
  | [] => s
  | k::l => along (s.step k) l

def word (s : Link D a b) : List ℕ → List ℕ
  | [] => []
  | k::l => s.sends k :: word (s.step k) l

theorem along_x (hl : Reduced a.near s.x u l) : (s.along l).x = l.getLastD s.x := by
  induction l generalizing s u with
  | nil => rfl
  | cons k l ih =>
    rw [Reduced] at hl
    have hk := (s.step_ok hl.1).1
    rw [along,List.getLastD_cons,ih _ (u:=some s.x) (hk.symm ▸ hl.2.2),hk]

theorem along_y (hl : Reduced a.near s.x u l) : (s.along l).y = (s.word l).getLastD s.y := by
  induction l generalizing s u with
  | nil => rfl
  | cons k l ih =>
    rw [Reduced] at hl
    have hk := s.step_ok hl.1
    rw [along,word,List.getLastD_cons,ih _ (u:=some s.x) (hk.1.symm ▸ hl.2.2),hk.2.1]

theorem reduced (hl : Reduced a.near s.x none l) : Reduced b.near s.y none (s.word l) := by
  induction l generalizing s with
  | nil => exact trivial
  | cons k l ih =>
    rw [Reduced,reduced_iff] at hl
    have hk := s.step_ok hl.1
    rw [word,Reduced,reduced_iff]
    refine ⟨s.valid hl.1,nofun,?_,?_⟩
    · rw [← hk.2.1]
      apply ih
      rw [hk.1];exact hl.2.2.1
    · cases l with
      | nil => exact trivial
      | cons j l =>
        have hj : j ∈ a.near (s.step k).x := hk.1.symm ▸ (show j ∈ a.near k from hl.2.2.1.1)
        have hi : s.x ∈ a.near (s.step k).x := hk.1.symm ▸ a.sym _ _ hl.1
        rw [word,Tree.avoids,← hk.2.2]
        exact fun e => hl.2.2.2 ((s.step k).sends_inj hj hi e)

theorem word_inj (hl : Reduced a.near s.x u l) (hm : Reduced a.near s.x u m)
    (h : s.word l = s.word m) : l = m := by
  induction l generalizing m s u with
  | nil => cases m <;> simp_all only [word,reduceCtorEq]
  | cons j l ih =>
    cases m with
    | nil => simp [word] at h
    | cons k m =>
      rw [word,word,List.cons.injEq] at h
      rw [Reduced] at hl hm
      obtain rfl := s.sends_inj hl.1 hm.1 h.1
      refine congrArg (List.cons j) (ih (s.step j) (u:=some s.x) ?_ ?_ h.2)
      · rw [(s.step_ok hl.1).1];exact hl.2.2
      · rw [(s.step_ok hl.1).1];exact hm.2.2

end Link
end
end Bethe.Net

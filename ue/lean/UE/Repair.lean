module
public import UE.Orientation
public import UE.Fibre

@[expose] public section
namespace UE.Repair
open Real Finset Filter Topology
open scoped Classical
noncomputable section
variable {V A M : Type} [Fintype M] {m k K n : ℕ} [DecidableEq V]

def Leaf (x : Table V m k) (I : Finset (Fin m)) (v : V) :=
  ∃ e ∈ I, ∃ j, x e j = v ∧ ∀ f ∈ I, ∀ h, x f h = v → f = e ∧ h = j

/-- Every residual set of rows touching T has a leaf in T distinct from the root. -/
def Loose (x : Table V m k) (i : V) (T : Finset V) :=
  i ∈ T ∧ ∀ I : Finset (Fin m), (∃ e ∈ I, ∃ j, x e j ∈ T) →
    ∃ v ∈ T, v ≠ i ∧ Leaf x I v

def Free (x : Table V m k) (K : ℕ) (i : V) :=
  ∃ T : Finset V, T.card ≤ K ∧ Loose x i T

variable {x : Table V m k} {i : V} {T : Finset V}

theorem less (h : Loose x i T) (I : Finset (Fin m)) (hi : ∀ e ∈ I, ∃ j, x e j ∈ T)
    (S : Finset V) (hs : i ∈ S) (ht : ∀ e ∈ I, ∀ j, x e j ∈ T → x e j ∈ S) :
    I.card < S.card := by
  induction I using Finset.strongInductionOn generalizing S with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h0|⟨a,ha⟩
    · simpa [h0] using card_pos.mpr (show S.Nonempty from ⟨_,hs⟩)
    obtain ⟨v,hv,hne,e,he,j,hj,hf⟩ := h.2 I ⟨a,ha,hi a ha⟩
    have hu : v ∈ S := hj ▸ ht e he j (hj.symm ▸ hv)
    have hl := ih (I.erase e) (erase_ssubset he) (fun f h => hi f (mem_of_mem_erase h))
      (S.erase v) (mem_erase.mpr ⟨Ne.symm hne,hs⟩) (by
        intro f h l hl
        obtain ⟨hne',hm⟩ := mem_erase.mp h
        exact mem_erase.mpr ⟨fun eq => hne' (hf f hm l eq).1,ht f hm l hl⟩)
    rw [card_erase_of_mem hu,card_erase_of_mem he] at hl
    have := card_pos.mpr (show I.Nonempty from ⟨_,he⟩)
    omega

theorem outside [Fintype V] (h : Free x K i) : i ∉ backbone x := by
  obtain ⟨T,_,h⟩ := h
  intro hi
  let S := backbone x
  have hh : internalRows x (S \ T) ⊆ internalRows x S := by
    intro e he
    exact (internal_iff ..).mpr (((internal_iff ..).mp he).trans sdiff_subset)
  have he (e : Fin m) (ha : e ∈ internalRows x S \ internalRows x (S \ T)) :
      ∃ j, x e j ∈ T := by
    obtain ⟨hl,hr⟩ := mem_sdiff.mp ha
    by_contra! h
    exact hr (mem_filter.mpr ⟨mem_univ _, fun j => mem_sdiff.mpr ⟨(mem_filter.mp hl).2 j,h j⟩⟩)
  have hl := less h _ he (S ∩ T) (mem_inter.mpr ⟨hi,h.1⟩) (by
    intro e ha j hj
    exact mem_inter.mpr ⟨(mem_filter.mp (mem_sdiff.mp ha).1).2 j,hj⟩)
  have hu := to_peak (grant (debit V 1) inside x) (S \ T)
  change _ ≤ grant (debit V 1) inside x S at hu
  rw [grant_apply,grant_apply,debit,debit,← internal_size,← internal_size] at hu
  have hc : (internalRows x S).card + (S \ T).card ≥ (internalRows x (S \ T)).card + S.card := by
    exact_mod_cast (show ((internalRows x S).card:ℝ) + (S \ T).card ≥
      (internalRows x (S \ T)).card + S.card by linarith)
  have := card_sdiff_add_card_inter S T
  rw [card_sdiff_of_subset hh] at hl
  omega

open Function
variable (W : Rules A M k) (s : Config M m)
def valid (x : Table V m k) (I : Finset (Fin m)) (z : V → A) :=
  ∀ e ∈ I, W.test (s e) (z ∘ x e)

theorem transport (h : Loose x i T) (I : Finset (Fin m)) (a b : A) :
    ∃ e : {z // valid W s x I z ∧ z i = a} ≃ {z // valid W s x I z ∧ z i = b},
      ∀ z j, j ∉ T ∨ (j ≠ i ∧ ∀ r ∈ I, ∀ l, x r l ≠ j) → (e z).val j = z.val j := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hm : ∃ e ∈ I, ∃ j, x e j ∈ T
    · obtain ⟨v,hv,hne,e,he,j,hj,hf⟩ := h.2 I hm
      obtain ⟨g,hg⟩ := ih (I.erase e) (erase_ssubset he)
      let D := fun z => valid W s x (I.erase e) z
      have dropV (z : V → A) (u : A) (hz : D z) : D (update z v u) := by
        intro f ha
        have h1 : update z v u ∘ x f = z ∘ x f := funext fun l =>
          update_of_ne (fun eq => (mem_erase.mp ha).1 (hf f (mem_of_mem_erase ha) l eq).1) _ _
        rw [h1]
        exact hz f ha
      have del (z : V → A) (hz : valid W s x I z) : D z :=
        fun f h => hz f (mem_of_mem_erase h)
      have uniq (z : V → A) : ∃! c, W.test (s e) (update z v c ∘ x e) := by
        have hh (c : A) : update z v c ∘ x e = update (z ∘ x e) j c := by
          ext l
          by_cases h : l = j
          · simp [h,hj]
          rw [update_of_ne h,comp_apply,update_of_ne (fun hh => h (hf e he l hh).2)]
          rfl
        simp_rw [hh]
        exact W.ue _ _ _
      let fill := fun z => update z v (uniq z).choose
      have undo (z : V → A) (hz : valid W s x I z) :
          fill (update z v a) = z := by
        have hu : W.test (s e) (update (update z v a) v (z v) ∘ x e) := by
          simpa using hz e he
        unfold fill
        rw [(uniq (update z v a)).unique (uniq (update z v a)).choose_spec.1 hu, update_idem,update_eq_self]
      have put (z : V → A) (hz : D z) : valid W s x I (fill z) := by
        intro f ha
        by_cases hh : f = e
        · subst f; exact (uniq z).choose_spec.1
        exact dropV z _ hz f (mem_erase.mpr ⟨hh,ha⟩)
      let trim (c : A) (z : {z // valid W s x I z ∧ z i = c}) :
          {z // D z ∧ z i = c} :=
        ⟨update z.val v a,dropV _ _ (del _ z.property.1),by rw [update_of_ne (Ne.symm hne), z.property.2]⟩
      have fixed (l : V) (hl : l ∉ T ∨ (l ≠ i ∧ ∀ r ∈ I, ∀ p, x r p ≠ l)) : l ≠ v :=
        fun e' => hl.elim (fun h => h (e'.symm ▸ hv)) (fun h => h.2 _ he _ (hj.trans e'.symm))
      have gv (z) : (g z).val v = z.val v := hg _ _ (Or.inr ⟨hne, fun f ha l eq =>
        (mem_erase.mp ha).1 (hf f (mem_of_mem_erase ha) l eq).1⟩)
      let restore (c : A) (z : {z // D z ∧ z i = c}) :
          {z // valid W s x I z ∧ z i = c} :=
        ⟨fill z.val,put _ z.property.1,by unfold fill; rw [update_of_ne (Ne.symm hne), z.property.2]⟩
      have tr (c : A) (z : {z // D z ∧ z i = c}) (hz : z.val v = a) :
          trim c (restore c z) = z := by
        apply Subtype.ext
        change update (update z.val v _) v a = z.val
        rw [update_idem]
        exact hz ▸ update_eq_self v z.val
      have rt (c : A) (z) : restore c (trim c z) = z := Subtype.ext (undo _ z.property.1)
      refine ⟨⟨fun z => restore b (g (trim a z)),fun z => restore a (g.symm (trim b z)),?_,?_⟩,?_⟩
      · intro z
        dsimp only
        rw [tr b _ ((gv (trim a z)).trans (update_self ..)),g.symm_apply_apply,rt]
      · intro z
        have h1 := gv (g.symm (trim b z))
        rw [g.apply_symm_apply] at h1
        dsimp only
        rw [tr a _ (h1.symm.trans (update_self ..)),g.apply_symm_apply,rt]
      · intro z l hl
        change update (g (trim a z)).val v _ l = _
        rw [update_of_ne (fixed l hl),hg _ _ (hl.imp_right fun h =>
          ⟨h.1,fun f ha => h.2 f (mem_of_mem_erase ha)⟩)]
        exact update_of_ne (fixed l hl) _ _
    · have stay (z) (c) (hz : valid W s x I z) : valid W s x I (update z i c) := by
        intro e he
        have h1 : update z i c ∘ x e = z ∘ x e := funext fun l =>
          update_of_ne (fun eq => hm ⟨e,he,l,by rw [eq]; exact h.1⟩) _ _
        rw [h1]
        exact hz e he
      refine ⟨⟨fun z => ⟨update z.val i b,stay _ _ z.property.1,update_self ..⟩,
        fun z => ⟨update z.val i a,stay _ _ z.property.1,update_self ..⟩,?_,?_⟩,?_⟩
      · intro z; apply Subtype.ext; simp [← z.property.2]
      · intro z; apply Subtype.ext; simp [← z.property.2]
      · intro z j hj
        exact update_of_ne (hj.elim (fun hj he => hj (by rw [he]; exact h.1)) And.left) _ _

theorem flexible (h : Free x K i) : Fibre.Flexible W (x,s) i K := by
  obtain ⟨T,ht,hT⟩ := h
  refine ⟨T,ht,fun a b => ?_⟩
  have he : valid W s x univ = solves W (x,s) := by ext; simp [valid,solves]
  obtain ⟨e,h⟩ := transport W s hT univ a b
  rw [← he]
  exact ⟨e,fun z j hj => h z j (Or.inl hj)⟩
end
end UE.Repair


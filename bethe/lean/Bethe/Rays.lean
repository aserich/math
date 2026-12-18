module
public import Bethe.Decor

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}

variable {a b : G.Dart}


def out (F : Finset G.E) (v : G.V) := (G.ports v).filter (fun a => a.1 ∈ F)
@[simp] theorem mem_out : a ∈ out F v ↔ G.src a = v ∧ a.1 ∈ F := by simp [out]

def otherSide (F : Finset G.E) (a : G.Dart) := G.comp (F.erase a.1) (G.dst a)

theorem Forest.no_return (h : G.Forest S) (hF : F ⊆ G.inner S) (ha : a.1 ∈ F) :
    ¬G.conn (F.erase a.1) (G.src a) (G.dst a) :=
  h.bridge (Subset.trans (erase_subset ..) hF) (hF ha) (notMem_erase _ _) (G.dart_link a)

theorem Forest.two_sides (h : G.Forest S) (hF : F ⊆ G.inner S) (ha : a.1 ∈ F) :
    G.comp F (G.src a) = G.comp (F.erase a.1) (G.src a) ∪ otherSide F a ∧
    Disjoint (G.comp (F.erase a.1) (G.src a)) (otherSide F a) := by
  refine ⟨?_,comp_disjoint (h.no_return hF ha)⟩
  have hh : G.src a ∈ G.comp (F.erase a.1) (G.left a.1) ∪ G.comp (F.erase a.1) (G.right a.1) := by
    rcases (G.dart_link a).ends.1 with h|h
    · exact mem_union_left _ (mem_comp.mpr (h ▸ conn.refl _))
    exact mem_union_right _ (mem_comp.mpr (h ▸ conn.refl _))
  have he := comp_insert_of_inside hh
  rw [insert_erase ha] at he
  rw [he,otherSide]
  rcases G.dart_link a with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
  rw [l,r,union_comm]

theorem Forest.other_erase (h : G.Forest S) (hF : F ⊆ G.inner S)
    (ha : a.1 ∈ F) (hb : b.1 ∈ F) (h0 : G.src a = G.src b) (h1 : a ≠ b) :
    otherSide (F.erase a.1) b = otherSide F b := by
  have he := same_port h (hF hb) h0 h1
  let A := (F.erase b.1).erase a.1
  have ht (x : G.V) (hx : G.touch a.1 x) : G.dst b ∉ G.comp A x := by
    intro hy
    have hc : G.conn (F.erase b.1) (G.src a) x := by
      have hp := (G.dart_link a).ends.1
      have hh : G.conn (F.erase b.1) (G.left a.1) (G.right a.1) := .edge (mem_erase.mpr ⟨he,ha⟩)
      rcases hp with hp|hp <;> rcases hx with hx|hx <;> rw [← hp,← hx]
      · exact .refl _
      · exact hh
      · exact hh.symm
      · exact .refl _
    rw [h0] at hc
    exact h.no_return hF hb (hc.trans ((mem_comp.mp hy).mono (erase_subset ..)))
  have ht' := comp_insert_of_outside (A:=A) (e:=a.1) (v:=G.dst b)
    (fun hx => (mem_union.mp hx).elim (ht _ (Or.inl rfl)) (ht _ (Or.inr rfl)))
  simp only [A,insert_erase (mem_erase.mpr ⟨he,ha⟩)] at ht'
  rw [otherSide,erase_right_comm,← ht'];rfl

theorem Forest.out_erase (h : G.Forest S) (hF : F ⊆ G.inner S) (ha : a.1 ∈ F) :
    out (F.erase a.1) (G.src a) = (out F (G.src a)).erase a := by
  ext b
  simp only [mem_out,mem_erase]
  exact ⟨fun p => ⟨fun he => p.2.1 (congrArg Prod.fst he),p.1,p.2.2⟩,
    fun p => ⟨p.2.1,same_port h (hF ha) p.2.1 p.1,p.2.2⟩⟩

theorem Forest.account (h : G.Forest S) (hF : F ⊆ G.inner S) {X : Type*}
    [AddCommMonoid X] (g : G.V → X) (v : G.V) :
    ∑ x ∈ G.comp F v, g x = g v + ∑ a ∈ out F v, ∑ x ∈ otherSide F a, g x := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases (out F v).eq_empty_or_nonempty with hv|⟨a,hpa⟩
    · have he : G.comp F v = {v} := by
        ext u;rw [mem_comp,mem_singleton]
        refine ⟨fun hh => (hh.closed (S:=fun x => x = v) ?_).mp rfl,fun h => h ▸ conn.refl _⟩
        intro e he
        exact iff_of_false (fun he' => notMem_empty (e,true) (hv ▸ mem_out.mpr ⟨he',he⟩))
          (fun he' => notMem_empty (e,false) (hv ▸ mem_out.mpr ⟨he',he⟩))
      simp [he,hv]
    obtain ⟨rfl,ha⟩ := mem_out.mp hpa
    obtain ⟨he,hd⟩ := h.two_sides (a:=a) hF ha
    rw [he,sum_union hd,ih _ (erase_ssubset ha) (Subset.trans (erase_subset ..) hF),
      h.out_erase (a:=a) hF ha,add_assoc]
    congr 1
    conv => rhs; rw [← sum_erase_add _ _ (mem_out.mpr ⟨rfl,ha⟩ : a ∈ out F (G.src a))]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨h₁,hb⟩ := mem_erase.mp hb
    obtain ⟨h₀,hb⟩ := mem_out.mp hb
    rw [h.other_erase hF ha hb h₀.symm (Ne.symm h₁)]
theorem Forest.strict_side (h : G.Forest S) (hF : F ⊆ G.inner S) (ha : a.1 ∈ F) :
    (otherSide F a).card < (G.comp F (G.src a)).card := by
  obtain ⟨he,hd⟩ := h.two_sides (a:=a) hF ha
  rw [he,card_union_of_disjoint hd]
  exact Nat.lt_add_of_pos_left (comp_pos _ _)

theorem Forest.recurse (h : G.Forest S) (hF : F ⊆ G.inner S) {X : Type*}
    [AddCommMonoid X] (g : G.V → X) (p : G.Dart → X)
    (hp : ∀ a : G.Dart, a.1 ∈ F → p a = g (G.dst a) +
      ∑ b ∈ (out F (G.dst a)).erase (G.rev a), p b) (ha : a.1 ∈ F) :
    p a = ∑ x ∈ otherSide F a, g x := by
  suffices hh : ∀ n : ℕ, ∀ b : G.Dart, b.1 ∈ F → (otherSide F b).card < n →
      p b = ∑ x ∈ otherSide F b, g x from hh _ _ ha (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ he => (Nat.not_lt_zero _ he).elim
  | succ n ih =>
    intro d hd hn
    have hF' := Subset.trans (erase_subset d.1 F) hF
    have ho := h.out_erase (a:=G.rev d) hF hd
    rw [fst_rev,src_rev] at ho
    rw [hp d hd,← ho,otherSide,h.account hF']
    congr 1
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨h0,hy⟩ := mem_out.mp hy
    have hsize := h.strict_side (a:=y) hF' hy
    have hs : G.src (G.rev d) = G.src y := (src_rev _).trans h0.symm
    have hy' := mem_erase.mp hy
    have hn' : G.rev d ≠ y := fun e => hy'.1 (by rw [← e,fst_rev])
    have he := h.other_erase (a:=G.rev d) hF hd hy'.2 hs hn'
    rw [fst_rev] at he
    rw [he,h0] at hsize
    rw [he]
    exact ih _ hy'.2 (hsize.trans_le (Nat.le_of_lt_succ hn))

end
end Bethe.Graph

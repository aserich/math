module
public import Occupy.Circuits

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}

def variablesOf (T : Pattern n d m k) := T.image (fun a => a.1.1)
def factorsOf (T : Pattern n d m k) := T.image (fun a => a.2.1)

theorem at_variable (ha : a ∈ T) : a.1.1 ∈ variablesOf T := mem_image_of_mem _ ha
theorem at_factor (ha : a ∈ T) : a.2.1 ∈ factorsOf T := mem_image_of_mem _ ha

def tag {I : Type} [DecidableEq I] (S : Finset I) (i : I) : Option ↥S :=
  if h : i ∈ S then some ⟨i,h⟩ else none

theorem tag_eq {I : Type} [DecidableEq I] {S : Finset I} {i j : I} (h : i ∈ S)
    (e : tag S i = tag S j) : i = j := by
  by_cases hj : j ∈ S
  · simp [tag,h,hj] at e
    exact e
  · simp [tag,h,hj] at e

abbrev Code (T : Pattern n d m k) (l : ℕ) := ZMod l →
  (Option ↥(variablesOf T) × Fin d × Fin d) × (Option ↥(factorsOf T) × Fin k × Fin k)

def Rep.code (T : Pattern n d m k) (X : Rep n d m k l) : Code T l := fun i =>
  ((tag (variablesOf T) (X.v i),X.x i,X.y i),(tag (factorsOf T) (X.u i),X.z i,X.w i))

def codeBound (d k M l : ℕ) := ((M+1)*(d*d)*((M+1)*(k*k)))^l

theorem code_card [NeZero l] (ht : T.card ≤ M) :
    Fintype.card (Code T l) ≤ codeBound d k M l := by
  have hv : (variablesOf T).card ≤ M := card_image_le.trans ht
  have hu : (factorsOf T).card ≤ M := card_image_le.trans ht
  simp only [Code,Fintype.card_fun,Fintype.card_prod,Fintype.card_option,Fintype.card_coe,
    ZMod.card,Fintype.card_fin,codeBound]
  gcongr

theorem cyclic_path [NeZero l] (P : ZMod l → Prop)
    (h : ∀ i, i ≠ 0 → (P i ↔ P (i+1))) (i : ZMod l) : P i ↔ P 0 := by
  have e (j : ℕ) : P (-(j:ZMod l)) ↔ P 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      by_cases hj : -((↑(j+1:ℕ)):ZMod l) = 0
      · rw [hj]
      rw [h _ hj,Nat.cast_succ,show -((j:ZMod l)+1)+1 = -j by abel]
      exact ih
  simpa using e (-i).val

variable [NeZero l] {Y : Rep n d m k l} {e : Ports n d ≃ Ports m k}

def hole (X : Rep n d m k l) := X.edges.erase (X.out 0)

theorem matched_out (H : X.Sane) (he : assigned (hole X) e) (i : ZMod l) (hi : i ≠ 0) :
    e (X.v i,X.x i) = (X.u i,X.z i) := by
  have h : X.out i ≠ X.out 0 :=
    fun h => hi (congrArg Prod.fst (H.inj (show X.edge (i,true) = X.edge (0,true) from h)))
  exact he _ (mem_erase.mpr ⟨h,X.out_mem _⟩)

theorem matched_back (H : X.Sane) (he : assigned (hole X) e) (i : ZMod l) :
    e (X.v (i+1),X.y (i+1)) = (X.u i,X.w i) :=
  he _ (mem_erase.mpr ⟨(H.ne _ _).symm,X.back_mem _⟩)

theorem code_inj (H : X.Sane) (G : Y.Sane) (hx : assigned (hole X) e)
    (hy : assigned (hole Y) e) (ht : ¬apart X.edges T) (hc : X.code T = Y.code T) :
    X = Y := by
  have hv (i) := congrArg (fun p => p.1.1) (congrFun hc i)
  have hu (i) := congrArg (fun p => p.2.1) (congrFun hc i)
  have a (i) : X.x i = Y.x i := congrArg (fun p => p.1.2.1) (congrFun hc i)
  have b (i) : X.y i = Y.y i := congrArg (fun p => p.1.2.2) (congrFun hc i)
  have c (i) : X.z i = Y.z i := congrArg (fun p => p.2.2.1) (congrFun hc i)
  have d (i) : X.w i = Y.w i := congrArg (fun p => p.2.2.2) (congrFun hc i)
  have h1 (i) (hi : i ≠ 0) : X.v i = Y.v i ↔ X.u i = Y.u i := by
    have hh := e.injective.eq_iff (a:=(X.v i,X.x i)) (b:=(Y.v i,Y.x i))
    rw [matched_out H hx _ hi,matched_out G hy _ hi] at hh
    simpa [a,c] using hh.symm
  have h2 (i) : X.u i = Y.u i ↔ X.v (i+1) = Y.v (i+1) := by
    have hh := e.injective.eq_iff (a:=(X.v (i+1),X.y (i+1))) (b:=(Y.v (i+1),Y.y (i+1)))
    rw [matched_back H hx,matched_back G hy] at hh
    simpa [b,d] using hh
  have hv' (i) : X.v i = Y.v i ↔ X.v 0 = Y.v 0 :=
    cyclic_path (fun i => X.v i = Y.v i) (fun j hj => (h1 j hj).trans (h2 j)) i
  have hu' (i) := (h2 i).trans (hv' _)
  have hv0 : X.v 0 = Y.v 0 := by
    unfold apart at ht
    push Not at ht
    obtain ⟨p,hp,q,hq,h⟩ := ht
    obtain ⟨i,rfl|rfl⟩ := Rep.mem_edges.mp hp
    · by_cases hi : X.v i = q.1.1
      · exact (hv' i).mp (tag_eq (hi.symm ▸ at_variable hq) (hv i))
      exact (hu' i).mp (tag_eq (show X.u i ∈ factorsOf T by rw [show X.u i = q.2.1 from h hi]; exact at_factor hq) (hu i))
    · by_cases hi : X.v (i+1) = q.1.1
      · exact (hv' _).mp (tag_eq (hi.symm ▸ at_variable hq) (hv _))
      exact (hu' i).mp (tag_eq (show X.u i ∈ factorsOf T by rw [show X.u i = q.2.1 from h hi]; exact at_factor hq) (hu i))
  exact Rep.eq_of_data (fun i => (hv' i).mpr hv0) (fun i => (hu' i).mpr hv0) a b c d
end
end Occupy

module
public import Bethe.Stem

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


/-- Extend two enumerations of a finite set of names to a bijection of
the ambient set. -/
theorem match_names {I A : Type} [Fintype I] (f g : I → A)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : Equiv.Perm A, ∀ i, e (f i) = g i := by
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  have : Finite (Set.range f) := Set.finite_range f
  refine ⟨e.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f i) (Set.mem_range_self i)]
  change ((Equiv.ofInjective g hg) ((Equiv.ofInjective f hf).symm
    ((Equiv.ofInjective f hf) i))).val = _
  rw [Equiv.symm_apply_apply];rfl

namespace Address

def relabel (e : Equiv.Perm Letter) (p : Letter → Address → Address) : Address → Address
  | [] => []
  | a::w => e a :: p a w

theorem relabel_inj (e : Equiv.Perm Letter) {p : Letter → Address → Address}
    (hp : ∀ a, Function.Injective (p a)) : Function.Injective (relabel e p) := by
  rintro (_|⟨a,t⟩) (_|⟨b,s⟩) h <;> simp only [relabel,List.cons.injEq,reduceCtorEq] at h ⊢
  obtain rfl := e.injective h.1
  exact ⟨rfl,hp a h.2⟩

theorem relabel_finite {I : Type} [Fintype I] (f g : I → Letter)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (p : I → Address → Address) (hp : ∀ a, Function.Injective (p a)) :
    ∃ φ : Address → Address, Function.Injective φ ∧ φ [] = [] ∧
      ∀ i t, φ (f i::t) = g i::p i t := by
  obtain ⟨e,he⟩ := match_names f g hf hg
  let q := Function.extend f p (fun _ => id)
  have hq (a : Letter) : Function.Injective (q a) := by
    by_cases h : ∃ i, f i = a
    · obtain ⟨i,rfl⟩ := h;unfold q;rw [hf.extend_apply];exact hp i
    unfold q;rw [Function.extend_apply' _ _ _ h];exact Function.injective_id
  exact ⟨relabel e q,relabel_inj e hq,rfl,fun i t => by rw [relabel,he];unfold q;rw [hf.extend_apply]⟩

end Address

namespace Tree.Ink
open Address
variable {T S : Tree} {X : T.Ink} {Y : S.Ink} {r s : ℕ}
    {v : T.V} {u : S.V} {i j : ℕ}

variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (g : ℕ → A → ℕ)

def sprinkle (X : T.Ink) : (T.tape ν).Ink where
  vertex x := X.vertex x.1
  edge x i := g (X.edge x.1 i) (T.read x i)
  reverse x i hi := by
    change g (X.edge (T.move x.1 i) (T.back x.1 i)) (T.read (T.hop x i) (T.back x.1 i)) = _
    rw [T.read_rev x hi,show X.edge _ _ = _ from X.reverse _ _ hi]

theorem stem_depends (X : T.Ink) (r : ℕ) {z z' : Cloud A} (hz : Set.EqOn z z' (away i)) :
    (sprinkle ν g X).stem r (v,z) i = (sprinkle ν g X).stem r (v,z') i := by
  induction r generalizing v i z z' with
  | zero => rfl
  | succ r ih =>
    refine stem_step.mpr ⟨ih hz,Equiv.refl _,fun j => ⟨?_,?_⟩⟩
    · exact congrArg (g (X.edge v j.val)) (hz (show [T.letter v j.val] ∈ away i from
        ⟨T.letter v j.val,[],rfl,(mem_erase.mp j.property).1⟩))
    apply ih
    rintro _ ⟨a,s,rfl,ha⟩
    have hn : a ≠ (T.letter v j.val).swap := fun e => ha (congrArg Prod.fst e)
    change z (jump (T.letter v j.val) (a::s)) = z' (jump (T.letter v j.val) (a::s))
    rw [jump_forward hn]
    exact hz ⟨T.letter v j.val,_,rfl,(mem_erase.mp j.property).1⟩

theorem stem_hop (X : T.Ink) (r : ℕ) (v : T.V) (z : Cloud A) (i : ℕ) :
    (sprinkle ν g X).stem r (T.hop (v,z) i) (T.back v i) =
    (sprinkle ν g X).stem r (T.move v i,z ∘ List.cons (T.letter v i)) (T.back v i) := by
  apply stem_depends
  rintro _ ⟨a,s,rfl,ha⟩
  exact congrArg z (jump_forward (a:=T.letter v i) (fun e => ha (congrArg Prod.fst e)) _)
theorem stem_intro (h : X.node 0 v = Y.node 0 u)
    (e : ↥((T.ports v).erase i) ≃ ↥((S.ports u).erase j)) (he : ∀ a,
      X.edge v a.val = Y.edge u (e a).val ∧
      X.stem r (T.move v a.val) (T.back v a.val) =
        Y.stem r (S.move u (e a).val) (S.back u (e a).val)) :
    X.stem (r+1) v i = Y.stem (r+1) u j := by
  induction r with
  | zero => exact stem_step.mpr ⟨h,e,he⟩
  | succ r ih => exact stem_step.mpr ⟨ih (fun a =>
      ⟨(he a).1,stem_smaller (he a).2 (Nat.le_succ _)⟩),e,he⟩

theorem stem_permute (h : X.stem r v i = Y.stem r u j) :
    ∃ φ : Address → Address, Function.Injective φ ∧ φ [] = [] ∧ ∀ z : Cloud A,
      (sprinkle ν g X).stem r (v,z ∘ φ) i = (sprinkle ν g Y).stem r (u,z) j := by
  induction r generalizing v i u j with
  | zero => exact ⟨id,Function.injective_id,rfl,fun _ => h⟩
  | succ r ih =>
    obtain ⟨h₀,e,he⟩ := stem_step.mp h
    choose p hp hn hc using fun a => ih (he a).2
    obtain ⟨φ,hφ,nφ,hpφ⟩ := relabel_finite
      (fun a : ↥((T.ports v).erase i) => T.letter v a.val)
      (fun a => S.letter u (e a).val)
      ((T.letter_inj v).comp Subtype.val_injective)
      ((S.letter_inj u).comp (Subtype.val_injective.comp e.injective)) p hp
    refine ⟨φ,hφ,nφ,fun z => stem_intro (stem_smaller h₀ (Nat.zero_le _)) e fun a => ⟨?_,?_⟩⟩
    · change g (X.edge v a.val) (z (φ [T.letter v a.val])) = g (Y.edge u (e a).val)
        (z [S.letter u (e a).val])
      rw [hpφ a [],hn a,(he a).1]
    change (sprinkle ν g X).stem r (T.hop (v,z ∘ φ) a.val) (T.back v a.val) =
      (sprinkle ν g Y).stem r (S.hop (u,z) (e a).val) (S.back u (e a).val)
    rw [stem_hop,stem_hop,show (z ∘ φ) ∘ List.cons (T.letter v a.val) =
      (z ∘ List.cons (S.letter u (e a).val)) ∘ p a from funext fun t => congrArg z (hpφ a t)]
    exact hc a _

theorem node_permute (h : X.node r v = Y.node r u) :
    ∃ φ : Address → Address, Function.Injective φ ∧ ∀ z : Cloud A,
      (sprinkle ν g X).node r (v,z ∘ φ) = (sprinkle ν g Y).node r (u,z) := by
  obtain ⟨φ,hφ,_,he⟩ := stem_permute ν g ((off_iff (T.spare_out v) (S.spare_out u)).mpr h)
  exact ⟨φ,hφ,fun z => (off_iff (X:=sprinkle ν g X) (Y:=sprinkle ν g Y) (v:=(v,z ∘ φ)) (u:=(u,z)) (T.spare_out v) (S.spare_out u)).mp (he z)⟩

theorem sprinkle_integral (h : X.node r v = Y.node r u)
    {f k : Cloud A → ℝ} (hf : Measurable f) (hk : ∀ x y,
     (sprinkle ν g X).node r (v,x) = (sprinkle ν g Y).node r (u,y) → f x = k y) :
    (∫ z, f z ∂iid ν) = ∫ z, k z ∂iid ν := by
  obtain ⟨φ,hφ,hh⟩ := node_permute ν g h
  have hp := preserve ν φ hφ
  calc
    _ = ∫ z, f z ∂(iid ν).map (fun z => z ∘ φ) := by rw [hp.map_eq]
    _ = _ := by
      rw [integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun z => hk _ _ (hh z))

end Tree.Ink
end
end Bethe

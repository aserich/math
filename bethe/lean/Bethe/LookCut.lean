module
public import Bethe.Shield

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

namespace Scope

theorem scene_eventually (D : Scope) (T : Tree) (n r : ℕ) (x : T.V × Ω) :
    ∀ᶠ d : ℕ in atTop, (D.scene (T.cut d).random n).node r x =
      (D.scene T.random n).node r x := by
  induction r generalizing x with
  | zero =>
    filter_upwards [T.cut_eventual x.1] with d hd
    exact congrArg number (Prod.ext rfl (congrArg Finset.card hd))
  | succ r ih =>
    have hh := (eventually_all_finset (T.ports x.1)
      (p:=fun i d => (D.scene (T.cut d).random n).node r (T.hop x i) =
        (D.scene T.random n).node r (T.hop x i))).mpr
      (fun i _ => ih (T.hop x i))
    filter_upwards [T.cut_eventual x.1,ih x,hh] with d hd he ht
    let e : ↥((T.cut d).seeds.ports x) ≃ ↥(T.seeds.ports x) :=
      { toFun := fun i => ⟨i.val,hd ▸ (show i.val ∈ (T.cut d).ports x.1 from i.property)⟩
        invFun := fun i => ⟨i.val,show i.val ∈ (T.cut d).ports x.1 by rw [hd];exact i.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Tree.Ink.step.mpr ⟨he,e,fun i => ⟨rfl,ht _ (e i).property⟩⟩

theorem view_eventually (D : Scope) (T : Tree) (r : ℕ) (x : T.V × Ω) (i : ℕ) :
    ∀ᶠ d : ℕ in atTop, D.view (T.cut d).random r x i = D.view T.random r x i := by
  let n := D.bin (T.priority x i)
  filter_upwards [D.scene_eventually T n r x,D.scene_eventually T n r (T.hop x i)] with d h h'
  exact Tree.Ink.face_iff.mpr ⟨rfl,.inl ⟨h,h'⟩⟩

theorem scene_cut (D : Scope) (d n : ℕ)
    (h : (D.scene T.random n).node (r+1) x = (D.scene T.random n).node (r+1) y) :
    (D.scene (T.cut d).random n).node r x = (D.scene (T.cut d).random n).node r y := by
  induction r using Nat.strong_induction_on generalizing x y with
  | ind r ih =>
  obtain ⟨h₀,e,he⟩ := Tree.Ink.step.mp h
  have hh (i : T.seeds.ports x) : T.keep d x.1 i.val ↔ T.keep d y.1 (e i).val :=
    and_congr (Iff.of_eq (congrArg (· ≤ d) (Tree.Ink.base h₀).2))
      (Iff.of_eq (congrArg (· ≤ d) (Tree.Ink.base (he i).2).2))
  let e' : ↥((T.cut d).seeds.ports x) ≃ ↥((T.cut d).seeds.ports y) :=
    { toFun := fun i => ⟨(e ⟨i.val,(mem_filter.mp i.property).1⟩).val,
        mem_filter.mpr ⟨Subtype.property _,(hh _).mp (mem_filter.mp i.property).2⟩⟩
      invFun := fun j =>
        let l : T.seeds.ports y := ⟨j.val,(mem_filter.mp j.property).1⟩
        ⟨(e.symm l).val,mem_filter.mpr ⟨(e.symm l).property,(hh (e.symm l)).mpr
          (by rw [e.apply_symm_apply];exact (mem_filter.mp j.property).2)⟩⟩
      left_inv := fun i => Subtype.ext (congrArg (fun a : T.seeds.ports x => a.val)
        (e.symm_apply_apply ⟨i.val,(mem_filter.mp i.property).1⟩))
      right_inv := fun i => Subtype.ext (congrArg (fun a : T.seeds.ports y => a.val)
        (e.apply_symm_apply ⟨i.val,(mem_filter.mp i.property).1⟩)) }
  cases r with
  | zero =>
    have hdeg : (T.cut d).seeds.degree x = (T.cut d).seeds.degree y := by
      simpa only [Fintype.card_coe,Tree.degree] using Fintype.card_congr e'
    exact congrArg (number (A:=ℕ×ℕ)) (Prod.ext (Tree.Ink.base h₀).1 hdeg)
  | succ r =>
    refine Tree.Ink.step.mpr ⟨ih r (by omega) h₀,e',fun i => ?_⟩
    obtain ⟨hs,hi⟩ := he ⟨i.val,(mem_filter.mp i.property).1⟩
    exact ⟨hs,ih r (by omega) hi⟩

theorem view_cut (D : Scope) (d : ℕ)
    (h : D.view T.random (r+1) x i = D.view T.random (r+1) y j) :
    D.view (T.cut d).random r x i = D.view (T.cut d).random r y j := by
  obtain ⟨he,hf⟩ := D.view_iff.mp h
  obtain ⟨hh,h'⟩ := Tree.Ink.face_iff.mp hf
  let t := D.bin (T.priority x i)
  exact D.view_iff.mpr ⟨he,Tree.Ink.face_iff.mpr ⟨hh,h'.imp
    (fun p => ⟨D.scene_cut d t p.1,D.scene_cut d t p.2⟩)
    (fun p => ⟨D.scene_cut d t p.1,D.scene_cut d t p.2⟩)⟩⟩

end Scope

namespace Tree
theorem bethe_cut (hc : 0 < c) (hW : T.Bounded W) :
    Tendsto (fun d => (T.cut d).bethe c) atTop (𝓝 (T.bethe c)) := by
  rw [bethe_eq hc hW]
  exact (optimum_limit hc hW).congr' (Eventually.of_forall fun d =>
    ((bethe_eq hc (T.cut_bounded hW d)).trans
      (optimum_best hc (T.cut_bounded hW d) (T.cut_cap d).finite)).symm)

theorem keep_eventually (T : Tree) (v : T.V) (i : ℕ) :
    ∀ᶠ n in atTop, (T.cut n).degree v = T.degree v ∧
      (T.cut n).degree (T.move v i) = T.degree (T.move v i) := by
  filter_upwards [T.cut_eventual v,T.cut_eventual (T.move v i)] with n hn hm
  exact ⟨congrArg Finset.card hn,congrArg Finset.card hm⟩
end Tree
end
end Bethe

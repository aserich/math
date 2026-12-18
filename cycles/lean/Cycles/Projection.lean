module
public import Cycles.Frame

@[expose] public section
namespace Cycles.Frame
noncomputable section
open Finset Real
open scoped Classical

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
variable (F : Frame I) (p : Dist U) (l : ℕ) (a : Anchor I)

abbrev Field (I U : Type) [Fintype I] (Y : Type) := Anchor I → (I → U) → Y

def Local {Y : Type} (f : Field I U Y) :=
  ∀ {a b : Anchor I} {e : Equiv.Perm I}, F.Link l a b e →
  ∀ {u v : I → U}, (∀ i ∈ F.B l a.2, v (e i) = u i) → f a u = f b v

def Causal {Y : Type} (f : Field I U Y) :=
  ∀ {a b : Anchor I} {e : Equiv.Perm I}, F.Link l a b e →
  ∀ {u v : I → U}, (∀ i ∈ F.B l a.2, a.1 i < a.1 a.2 → v (e i) = u i) → f a u = f b v

def Past {Y : Type} (f : Field I U Y) :=
  ∀ a (u v : I → U), (∀ i, a.1 i < a.1 a.2 → v i = u i) → f a u = f a v

def Space := F.Arrow l a × (I → U)
instance : Fintype (F.Space (U := U) l a) := by unfold Space; infer_instance

def prob : Dist (F.Space (U := U) l a) := (Dist.uniform _).prod (p.iid I)

def fill (u : I → U) (z : F.Arrow l a) (v : I → U) : I → U :=
  patch (F.B l z.val.1.2) (u ∘ z.val.2.symm) v

def look {Y : Type} (f : Field I U Y) (u : I → U) (x : F.Space (U := U) l a) : Y :=
  f x.1.val.1 (F.fill l a u x.1 x.2)

def project (f : Field I U ℝ) (u : I → U) :=
  (F.prob p l a).E (F.look l a f u)

theorem project_eq (f : Field I U ℝ) (u : I → U) :
    F.project p l a f u = (Dist.uniform (F.Arrow l a)).E
      (fun z => (p.iid I).E fun v => f z.val.1 (F.fill l a u z v)) :=
  Dist.prod_E (Dist.uniform _) (p.iid I) (fun x => F.look l a f u x)

variable {F l a} {b : Anchor I} {e : Equiv.Perm I} {u v : I → U}

omit [DecidableEq I] [Fintype U] in
theorem Local.mono {Y : Type} {f : Field I U Y} {m : ℕ} (h : F.Local l f) (hm : l ≤ m) :
    F.Local m f := fun h' _ _ hu => h (h'.mono hm) fun i hi => hu i (F.subset hm _ hi)

omit [DecidableEq I] [Fintype U] in
theorem Causal.mono {Y : Type} {f : Field I U Y} {m : ℕ} (h : F.Causal l f) (hm : l ≤ m) :
    F.Causal m f := fun h' _ _ hu => h (h'.mono hm) fun i hi => hu i (F.subset hm _ hi)

omit [DecidableEq I] [Fintype U] in
theorem fill_in (z : F.Arrow l a) (u v : I → U) (i : I) (hi : i ∈ F.B l a.2) :
    F.fill l a u z v (z.val.2 i) = u i := by
  rw [fill,patch_in ((F.ball z.property.1 i).mpr hi)]
  simp

omit [DecidableEq I] [Fintype U] in
theorem fill_same (h : F.Link l a b e) (z : F.Arrow l a) (w : I → U)
    (hu : ∀ i ∈ F.B l a.2, v (e i) = u i)
    (j : I) :
    F.fill l a u z w j = F.fill l b v (F.shift h z) w j := by
  let t := z.val.1
  let r := z.val.2
  change patch (F.B l t.2) (u ∘ r.symm) w j =
    patch (F.B l t.2) (v ∘ (e.symm.trans r).symm) w j
  by_cases hj : j ∈ F.B l t.2
  · rw [patch_in hj,patch_in hj]
    exact (hu _ ((F.ball (F.inv z.property.1) j).mpr hj)).symm
  · rw [patch_out hj,patch_out hj]

theorem project_local (F : Frame I) (l : ℕ) (f : Field I U ℝ) :
    F.Local l (fun a u => F.project p l a f u) := by
  intro a b e h u v hu
  dsimp only
  rw [project_eq,project_eq,← Dist.uniform_comp (F.shift h)]
  apply Dist.eq
  intro z
  apply Dist.eq
  intro w
  exact congrArg (f z.val.1) (funext (fill_same h z w hu))

theorem project_causal (F : Frame I) (l : ℕ) {f : Field I U ℝ} (hf : Past f) :
    F.Causal l (fun a u => F.project p l a f u) := by
  intro a b e h u v hu
  dsimp only
  rw [project_eq,project_eq,← Dist.uniform_comp (F.shift h)]
  apply Dist.eq
  intro z
  apply Dist.eq
  intro w
  apply hf z.val.1
  intro j hj
  let t := z.val.1
  let r := z.val.2
  change patch (F.B l t.2) (v ∘ (e.symm.trans r).symm) w j =
    patch (F.B l t.2) (u ∘ r.symm) w j
  by_cases hin : j ∈ F.B l t.2
  · rw [patch_in hin,patch_in hin]
    have he := (z.property.inv.2 j hin _ (F.center l _)).mpr hj
    rw [F.root z.property.inv.1] at he
    exact hu _ ((F.ball z.property.inv.1 j).mpr hin) he
  · rw [patch_out hin,patch_out hin]

theorem integral (F : Frame I) (l : ℕ) (f : Field I U ℝ) :
    ∑ a, (p.iid I).E (fun u => F.project p l a f u) =
      ∑ a, (p.iid I).E (f a) := by
  refine Eq.trans ?_ (F.balance l (fun a => (p.iid I).E (f a)))
  apply sum_congr rfl
  intro a _
  simp_rw [project_eq]
  rw [Dist.swap]
  apply Dist.eq
  intro z
  let B := F.B l z.val.1.2
  let g := fun u => (p.iid I).E (fun w => f z.val.1 (patch B u w))
  exact (p.permute z.val.2.symm g).trans (p.mix B _)

theorem orthogonal (F : Frame I) (l : ℕ) (f t : Field I U ℝ) (ht : F.Local l t) :
    ∑ a, (p.iid I).E (fun u => F.project p l a f u * t a u) =
      ∑ a, (p.iid I).E (fun u => f a u * t a u) := by
  refine Eq.trans ?_ (F.integral p l (fun a u => f a u * t a u))
  apply sum_congr rfl
  intro a _
  apply Dist.eq
  intro u
  rw [project_eq,project_eq,← Dist.right]
  apply Dist.eq
  intro z
  rw [← Dist.right]
  apply Dist.eq
  intro w
  rw [ht z.property (fill_in z u w)]

end
end Cycles.Frame

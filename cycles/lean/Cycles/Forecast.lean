module
public import Cycles.Martingale
public import Cycles.Entropy

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real Cycles.Frame Sorted
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X] [OrderBot X]

/-- A possibly non-local scan in random order. All thresholds are cuts
of a finite partition of the unit interval. -/
structure ScanLaw (I X : Type) [Fintype I] [Fintype X] [LinearOrder X] where
  g : Grid
  θ : Field I g.X (Dist X)
  mem : ∀ a u x, (θ a u).tail x ∈ g.pts
  past : Past θ

namespace ScanLaw
variable (L : ScanLaw I X)

def Y (r : Priority I) (u : I → L.g.X) (i : I) := (L.θ (r,i) u).draw (u i).val
def hit (x : X) : Field I L.g.X ℝ := fun a u =>
  if x ≤ L.Y a.1 u a.2 then 1 else 0
def ent : Field I L.g.X ℝ := fun a u => (L.θ a u).H
def energy (H : (I → X) → ℝ) :=
  (Dist.uniform (Priority I)).E (fun r => (L.g.law.iid I).E (fun u => H (L.Y r u)))
def value (H : (I → X) → ℝ) := total L.g.law L.ent + L.energy H

def exactScan (H : (I → X) → ℝ) : ScanLaw I X where
  g := Chain.cuts H
  θ a u := Chain.kernel H a.1 u a.2
  mem a _ := Chain.cuts_mem H a.1 a.2 _
  past _ _ _ h := Chain.kernel_past _ _ _ (fun j hj => (h j hj).symm)

theorem exact_value (H : (I → X) → ℝ) :
    (exactScan H).value H = log (partition H) := by
  rw [value,energy,total,← Dist.add]
  refine ((Dist.uniform (Priority I)).eq ?_).trans (Dist.const _ _)
  intro r
  rw [← Dist.add]
  have hy (u : I → (Chain.cuts H).X) : (exactScan H).Y r u = Chain.outcome H r u :=
    funext fun i => (Chain.output H r u i).symm
  refine Eq.trans ?_ (Chain.exact_pressure H r)
  apply Dist.eq
  intro u
  exact congrArg (fun x => (∑ i, (exactScan H).ent (r,i) u) + H x) (hy u)

variable (F : Frame I) (l : ℕ)

def forecast (a : Anchor I) (u : I → L.g.X) (x : X) : Dist L.g.X :=
  (F.prob L.g.law l a).image fun z =>
    ⟨(F.look l a L.θ u z).tail x,L.mem _ _ x⟩

def level (x : X) : Field I L.g.X L.g.X := fun a u => ⟨(L.θ a u).tail x,L.mem _ _ x⟩

omit [DecidableEq I] [OrderBot X] in
theorem level_past (x : X) : Past (L.level x) := by
  intro a u v h
  apply Subtype.ext
  change (L.θ a u).tail x = (L.θ a v).tail x
  rw [L.past a u v h]

omit [OrderBot X] in
theorem forecast_eq (a : Anchor I) (u : I → L.g.X) (x : X) (f : L.g.X → ℝ) :
    (L.forecast F l a u x).E f = F.project L.g.law l a (fun b v => f (L.level x b v)) u :=
  Dist.image_E (F.prob L.g.law l a) (F.look l a (L.level x) u) f

omit [OrderBot X] in
theorem forecast_causal : F.Causal l (L.forecast F l) := by
  intro a b e h u v hu
  funext x
  apply Dist.ext_E
  intro f
  rw [forecast_eq,forecast_eq]
  exact F.project_causal L.g.law l (f := fun c w => f (L.level x c w))
    (fun c s t hs => congrArg f (L.level_past x c s t hs)) h hu

def bundle (a : Anchor I) (u : I → L.g.X) : Bundle X L.g where
  d := L.forecast F l a u
  mono := by
    intro i j h t
    rw [Dist.tail,Dist.tail,forecast_eq,forecast_eq,project,project]
    apply Dist.mono
    intro z
    have he (c : Anchor I) (w : I → L.g.X) : L.level j c w ≤ L.level i c w :=
      (L.θ c w).tail_anti h
    unfold look
    dsimp only
    split
    next ht => rw [ite_eq_left (ht.trans (he _ _))]
    next => split <;> simp
  first t := by
    rw [Dist.tail,forecast_eq,project]
    have he (c : Anchor I) (w : I → L.g.X) : t ≤ L.level ⊥ c w := by
      change t.val ≤ (L.θ c w).tail ⊥
      rw [Dist.tail_bot]
      exact (L.g.bound _ t.property).2
    simp only [he,ite_true]
    exact Dist.const _ _

def zGrid : Grid := Grid.Of (univ.image (fun y : Anchor I × (I → L.g.X) × X × L.g.X =>
  (L.forecast F l y.1 y.2.1 y.2.2.1).tail y.2.2.2))

omit [OrderBot X] in
theorem z_mem (a : Anchor I) (u : I → L.g.X) (x : X) (t : L.g.X) :
    (L.forecast F l a u x).tail t ∈ (L.zGrid F l).pts :=
  Grid.mem_Of (mem_image.mpr ⟨(a,u,x,t),mem_univ _,rfl⟩) (Dist.tail_bounds ..)

def sorted (z : (L.zGrid F l).X) : Field I L.g.X (Dist X) :=
  fun a u => (L.bundle F l a u).sorted z.val

theorem sorted_causal (z : (L.zGrid F l).X) : F.Causal l (L.sorted F l z) := by
  intro a b e h u v hu
  change ofTails L.g (fun i => (L.forecast F l a u i).draw z.val) =
    ofTails L.g (fun i => (L.forecast F l b v i).draw z.val)
  rw [L.forecast_causal F l h hu]

theorem sorted_mem (z : (L.zGrid F l).X) (a : Anchor I) (u : I → L.g.X) (x : X) :
    (L.sorted F l z a u).tail x ∈ L.g.pts := by
  rw [sorted,Bundle.sorted_tail _ ((L.zGrid F l).bound _ z.property).2]
  exact Subtype.property _

def rule (z : (L.zGrid F l).X) : ScanLaw I X where
  g := L.g
  θ := L.sorted F l z
  mem := L.sorted_mem F l z
  past a _ _ h := L.sorted_causal F l z (F.link_id l a) (fun i _ hi => h i hi)

def score (x : X) : Field I L.g.X ℝ := F.pred L.g.law l (L.hit x)

theorem score_eq (x : X) (a : Anchor I) (u : I → L.g.X) :
    L.score F l x a u = (L.forecast F l a u x).tail (u a.2) := by
  rw [score,pred,Dist.tail,forecast_eq,project,project]
  apply Dist.eq
  intro z
  let b := z.1.val.1
  let w := F.fill l a u z.1 z.2
  have hw : w b.2 = u a.2 := by
    have h := fill_in z.1 u z.2 a.2 (F.center _ _)
    rwa [F.root z.1.property.1] at h
  change (if x ≤ (L.θ b w).draw (w b.2).val then (1:ℝ) else 0) =
    (if u a.2 ≤ L.level x b w then 1 else 0)
  rw [hw]
  simp only [Dist.draw_ge _ _ (L.g.bound _ (u a.2).property).2]
  rfl

theorem quantile (z : (L.zGrid F l).X) (a : Anchor I) (u : I → L.g.X) (x : X) :
    x ≤ (L.rule F l z).Y a.1 u a.2 ↔ z.val ≤ L.score F l x a u := by
  rw [score_eq]
  exact (L.bundle F l a u).open_iff ((L.zGrid F l).bound _ z.property).2 (u a.2) x
theorem score_mem (x : X) (a : Anchor I) (u : I → L.g.X) :
    L.score F l x a u ∈ (L.zGrid F l).pts := by rw [score_eq]; exact L.z_mem .. 

theorem score_anti (a : Anchor I) (u : I → L.g.X) :
    Antitone (fun x => L.score F l x a u) := by
  intro x y h
  simp only [score_eq]
  exact (L.bundle F l a u).mono _ _ h _

theorem score_local (x : X) : F.Local l (L.score F l x) := F.project_local L.g.law l (L.hit x)

omit [DecidableEq I] in
theorem hit_bounds (x : X) (a : Anchor I) (u : I → L.g.X) : L.hit x a u ∈ Set.Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

theorem sorted_entropy (a : Anchor I) (u : I → L.g.X) :
    F.pred L.g.law l L.ent a u ≤
      (L.zGrid F l).law.E (fun z => (L.rule F l z).ent a u) :=
  (L.bundle F l a u).entropy (F.prob L.g.law l a) (F.look l a L.θ u)
    (fun _ x => L.mem _ _ x) (fun _ => rfl) _ (L.z_mem F l a u)

theorem entropy_compare : total L.g.law L.ent ≤
    (L.zGrid F l).law.E (fun z => total L.g.law (L.rule F l z).ent) := by
  rw [← F.tower _ l L.ent]
  refine (total_mono _ (L.sorted_entropy F l)).trans_eq ?_
  unfold total
  simp only [← Dist.sum]
  rw [Dist.swap (L.zGrid F l).law]
  apply Dist.eq
  intro r
  rw [Dist.swap]

end ScanLaw
end
end Cycles

module
public import Bethe.World

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

/-! Ordinary marked rooted networks. A locally finite component is
enumerated in ℕ, with any remaining indices unused. A transport sees
neither this enumeration nor any data outside the component. The
auxiliary coordinates allow a vertex decoration and directed messages.
We use the full coordinate σ-algebra, with no Borel choice of ports. -/

def Reduced (adj : ℕ → Finset ℕ) (i : ℕ) (parent : Option ℕ) : List ℕ → Prop
  | [] => True
  | j::l => j ∈ adj i ∧ some j ≠ parent ∧ Reduced adj j (some i) l

/-- Unique nonbacktracking paths. The endpoint of the empty path is i. -/
def Acyclic (adj : ℕ → Finset ℕ) := ∀ i l k,
  Reduced adj i none l → Reduced adj i none k → l.getLastD i = k.getLastD i → l = k

structure Net (c W : ℝ) where
  near : ℕ → Finset ℕ
  b : ℕ → ℝ
  w : ℕ → ℕ → ℝ
  x : ℕ → ℝ
  u : ℕ → ℕ → ℝ
  sym : ∀ i, ∀ j ∈ near i, i ∈ near j
  forest : Acyclic near
  flip : ∀ i, ∀ j ∈ near i, w i j = w j i
  hb : ∀ i, b i ∈ Set.Icc 0 W
  hw : ∀ i j, w i j ∈ Set.Icc 0 W
  hx : ∀ i, Allowed c (x i)

namespace Net
variable {c W : ℝ} {a b : Net c W} {i j k : ℕ}

def arr (a : Net c W) := (a.near,a.b,a.w,a.x,a.u)
instance : MeasurableSpace (Net c W) := .comap arr inferInstance

theorem marr : Measurable (arr (c:=c) (W:=W)) := .of_comap_le le_rfl

theorem mnear (i : ℕ) : Measurable fun a : Net c W => a.near i :=
  (measurable_pi_apply i).comp marr.fst
theorem mb (i : ℕ) : Measurable fun a : Net c W => a.b i :=
  (measurable_pi_apply i).comp marr.snd.fst
theorem mw (i j : ℕ) : Measurable fun a : Net c W => a.w i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp marr.snd.snd.fst)
theorem mx (i : ℕ) : Measurable fun a : Net c W => a.x i :=
  (measurable_pi_apply i).comp marr.snd.snd.snd.fst
theorem mu (i j : ℕ) : Measurable fun a : Net c W => a.u i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp marr.snd.snd.snd.snd)

theorem measurable {A : Type} [MeasurableSpace A] {f : A → Net c W}
    (h : Measurable (fun z => (f z).arr)) : Measurable f := by
  rw [measurable_iff_comap_le]
  unfold instMeasurableSpace
  rw [MeasurableSpace.comap_comp]
  exact h.comap_le

def Reach (a : Net c W) := Relation.ReflTransGen (fun i j => j ∈ a.near i)

/-- An isomorphism on a union of connected components; onto its
image by definition, with no constraints on unused indices. -/
structure Iso (a b : Net c W) where
  dom : Set ℕ
  e : ℕ → ℕ
  inj : Set.InjOn e dom
  closed : ∀ i ∈ dom, ∀ j ∈ a.near i, j ∈ dom
  adj : ∀ i ∈ dom, (a.near i).image e = b.near (e i)
  field : ∀ i ∈ dom, a.b i = b.b (e i)
  aux : ∀ i ∈ dom, a.x i = b.x (e i)
  weight : ∀ i ∈ dom, ∀ j ∈ a.near i, a.w i j = b.w (e i) (e j)
  msg : ∀ i ∈ dom, ∀ j ∈ a.near i, a.u i j = b.u (e i) (e j)

theorem Iso.edge (E : Iso a b) (hi : i ∈ E.dom) (hj : j ∈ E.dom) :
    E.e j ∈ b.near (E.e i) ↔ j ∈ a.near i := by
  rw [← E.adj i hi,mem_image]
  exact ⟨fun ⟨t,ht,he⟩ => E.inj (E.closed _ hi t ht) hj he ▸ ht,fun h => ⟨_,h,rfl⟩⟩

abbrev Root (c W : ℝ) := Net c W × ℕ
abbrev Cost (c W : ℝ) := Net c W → ℕ → ℕ → ℝ≥0∞

def Invariant (f : Cost c W) := ∀ {a b : Net c W} (E : Iso a b),
  ∀ i ∈ E.dom, ∀ j ∈ E.dom, f a i j = f b (E.e i) (E.e j)

/-- Full mass transport on the unnumbered marked component. -/
structure Law (c W : ℝ) where
  μ : Measure (Root c W)
  [prob : IsProbabilityMeasure μ]
  transport : ∀ f : Cost c W, (∀ i j, Measurable fun a => f a i j) →
    Invariant f → (∀ a i j, ¬ a.Reach i j → f a i j = 0) →
    (∫⁻ v, ∑' j, f v.1 v.2 j ∂μ) = ∫⁻ v, ∑' j, f v.1 j v.2 ∂μ
attribute [instance] Law.prob

theorem Law.adjacent (L : Law c W) (f : Cost c W) (hf : ∀ i j, Measurable fun a => f a i j)
    (hi : ∀ {a b : Net c W} (E : Iso a b), ∀ i ∈ E.dom, ∀ j ∈ a.near i,
      f a i j = f b (E.e i) (E.e j)) :
    (∫⁻ v, ∑ j ∈ v.1.near v.2, f v.1 v.2 j ∂L.μ) =
      ∫⁻ v, ∑ j ∈ v.1.near v.2, f v.1 j v.2 ∂L.μ := by
  let g : Cost c W := fun a i j => if j ∈ a.near i then f a i j else 0
  have hm (i j : ℕ) : Measurable fun a => g a i j :=
    Measurable.ite ((measurableSet_mem_finset j).preimage (mnear i)) (hf i j) measurable_const
  have he : Invariant g := by
    intro a b E i h j hj
    unfold g
    simp only [E.edge h hj]
    split
    · exact hi E i h _ ‹_›
    · rfl
  have hz (a : Net c W) (i j : ℕ) (h : ¬ a.Reach i j) : g a i j = 0 :=
    ite_eq_right fun e => h (.single e)
  refine Eq.trans ?_ ((L.transport g hm he hz).trans ?_)
  · refine lintegral_congr fun v => Eq.symm ?_
    rw [tsum_eq_sum (s:=v.1.near v.2) (fun j hj => ite_eq_right hj)]
    exact sum_congr rfl fun j hj => ite_eq_left hj
  refine lintegral_congr fun v => ?_
  rw [tsum_eq_sum (s:=v.1.near v.2) (fun j hj => ite_eq_right fun h => hj (v.1.sym j _ h))]
  exact sum_congr rfl fun j hj => ite_eq_left (v.1.sym _ _ hj)

end Net
end
end Bethe

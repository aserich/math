module
public import Bethe.Transport

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable (T : Bethe.Tree) {c W L t s : ℝ} {d k r n : ℕ}


def prune (p : T.V → ℕ → Prop) (hm : ∀ i, MeasurableSet {v | p v i})
    (hs : ∀ v, ∀ i ∈ T.ports v, p v i ↔ T.flip p v i) : Tree where
  V := T.V
  μ := T.μ
  ports v := (T.ports v).filter (p v)
  move := T.move
  back := T.back
  b := T.b
  w := T.w
  mp := meas_filter T.mp hm
  mm := T.mm
  mr := T.mr
  mb := T.mb
  mw := T.mw
  hb := T.hb
  hw := T.hw
  incidence v i h := mem_filter.mpr ⟨T.incidence _ _ (mem_filter.mp h).1,
    (hs _ _ (mem_filter.mp h).1).mp (mem_filter.mp h).2⟩
  reverse v i h := T.reverse v i (mem_filter.mp h).1
  twice v i h := T.twice v i (mem_filter.mp h).1
  same v i h := T.same v i (mem_filter.mp h).1
  balance f hf := by
    let g (v : T.V) (i : ℕ) := if p v i then f v i else 0
    have hg (i : ℕ) : Measurable (fun v => g v i) := Measurable.ite (hm i) (hf i) measurable_const
    simp only [sum_filter]
    exact (T.balance g hg).trans (lintegral_congr fun v => sum_congr rfl fun i hi =>
      if_congr (hs v i hi).symm rfl rfl)

def keep (d : ℕ) (v : T.V) (i : ℕ) := T.degree v ≤ d ∧ T.degree (T.move v i) ≤ d

theorem keep_m (d i : ℕ) : MeasurableSet {v | T.keep d v i} :=
  (measurableSet_le T.mdegree measurable_const).inter
    (measurableSet_le (T.mdegree.comp (T.mm i)) measurable_const)

theorem keep_rev (d : ℕ) (v : T.V) (i : ℕ) (hi : i ∈ T.ports v) :
    T.keep d v i ↔ T.flip (T.keep d) v i := by
  rw [flip,keep,keep,T.reverse v i hi,and_comm]

def cut (d : ℕ) : Tree := T.prune (T.keep d) (T.keep_m d) (T.keep_rev d)

@[simp] theorem cut_ports (d : ℕ) (v : T.V) :
    (T.cut d).ports v = (T.ports v).filter (T.keep d v) := rfl

@[simp] theorem mem_cut {v : T.V} {i : ℕ} :
    i ∈ (T.cut d).ports v ↔ i ∈ T.ports v ∧ T.degree v ≤ d ∧ T.degree (T.move v i) ≤ d :=
  mem_filter

theorem cut_mono (h : k ≤ d) (v : T.V) : (T.cut k).ports v ⊆ (T.cut d).ports v :=
  fun _ hi => (T.mem_cut).mpr ⟨((T.mem_cut).mp hi).1,((T.mem_cut).mp hi).2.1.trans h,((T.mem_cut).mp hi).2.2.trans h⟩

theorem cut_sub (d : ℕ) (v : T.V) : (T.cut d).ports v ⊆ T.ports v := filter_subset ..

theorem cut_cap (d : ℕ) : (T.cut d).Cap d := by
  intro v
  by_cases h : T.degree v ≤ d
  · exact (card_le_card (T.cut_sub d v)).trans h
  have he : (T.cut d).ports v = ∅ := eq_empty_of_forall_notMem fun _ hi => h ((T.mem_cut).mp hi).2.1
  rw [degree,he,card_empty];exact Nat.zero_le _

theorem cut_full (h : T.Cap d) (v : T.V) : (T.cut d).ports v = T.ports v :=
  Subset.antisymm (T.cut_sub d v) (fun _ hi => (T.mem_cut).mpr ⟨hi,h _,h _⟩)

theorem cut_eventual (v : T.V) : ∀ᶠ d : ℕ in atTop, (T.cut d).ports v = T.ports v := by
  let k := T.degree v + (T.ports v).sup (fun i => T.degree (T.move v i))
  filter_upwards [eventually_ge_atTop k] with d hd
  refine Subset.antisymm (T.cut_sub d v) fun i hi => (T.mem_cut).mpr ⟨hi,?_,?_⟩
  · exact le_trans (Nat.le_add_right ..) hd
  exact (le_sup (f:=fun i => T.degree (T.move v i)) hi).trans ((Nat.le_add_left ..).trans hd)

theorem cut_bounded (h : T.Bounded W) (d : ℕ) : (T.cut d).Bounded W := h

def field (s : ℝ) (hs : 0 ≤ s) : Tree :=
  { T with
    b := fun v => T.b v + s, mb := T.mb.add measurable_const,
    hb := fun v => add_nonneg (T.hb v) hs}

theorem field_bounded (h : T.Bounded W) (hs : 0 ≤ s) : (T.field s hs).Bounded (W+s) :=
  ⟨add_nonneg h.1 hs,fun v => add_le_add_left (h.2.1 v) _,
    fun v i => (h.2.2 v i).trans (le_add_of_nonneg_right hs)⟩

def change (b w : ℝ → ℝ) (hb : Measurable b) (hw : Measurable w)
    (hb' : ∀ x, 0 ≤ x → 0 ≤ b x) (hw' : ∀ x, 0 ≤ x → 0 ≤ w x) : Tree :=
  { T with
    b := fun v => b (T.b v), w := fun v i => w (T.w v i),
    mb := hb.comp T.mb, mw := fun i => hw.comp (T.mw i),
    hb := fun v => hb' _ (T.hb v), hw := fun v i => hw' _ (T.hw v i),
    same := fun v i hi => congrArg w (T.same v i hi)}

end
end Bethe.Tree

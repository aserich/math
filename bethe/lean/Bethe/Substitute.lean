module
public import Bethe.OrderIdentity

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

/-! Replace selected edges by a fixed positive unary field at each
of their two ends. This gives a monotone perturbation and separates
the two sides without keeping the weight of the deleted edge. -/

def toll (c W : ℝ) := |W| + |W/c|

theorem toll_nn (c W : ℝ) : 0 ≤ toll c W := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem toll_le {c W t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (h : t ≤ W) :
    log (1+t) + log (1+t/c) ≤ toll c W := by
  have hh := div_le_div_of_nonneg_right h hc.le
  unfold toll
  linarith only [hh,h,log_le_sub_one_of_pos (show 0 < 1+t by positivity),
    log_le_sub_one_of_pos (show 0 < 1+t/c by positivity),le_abs_self W,le_abs_self (W/c)]

structure Omit (T : Tree) (N : ℕ) where
  drop : T.V → ℕ → Prop
  test : ∀ i, MeasurableSet {v | drop v i}
  rev : ∀ v, ∀ i ∈ T.ports v, drop v i ↔ T.flip drop v i
  low : ∀ v, ∀ i ∈ T.ports v, drop v i → T.degree v ≤ N

variable {T : Tree} {N n r i j R : ℕ} {a b c W t : ℝ} {x y : T.V → ℝ}
    {v : T.V} {A B : T.Omit N}

namespace Omit

def includes (B A : T.Omit N) := ∀ v, ∀ i ∈ T.ports v, A.drop v i → B.drop v i

variable (A)

def live (v : T.V) (i : ℕ) := ¬A.drop v i

def cut : Tree := T.prune A.live
  (fun i => (A.test i).compl) (fun v i hi => not_congr (A.rev v i hi))

def extra (c W : ℝ) (v : T.V) (i : ℕ) := if A.drop v i then toll c W else 0

theorem mextra (c W : ℝ) : T.Messages (A.extra c W) :=
  fun i => Measurable.ite (A.test i) measurable_const measurable_const

theorem extra_le (c W : ℝ) (v : T.V) (i : ℕ) :
    A.extra c W v i ∈ Set.Icc (0:ℝ) (toll c W) := by
  unfold extra
  split
  · exact ⟨toll_nn _ _,le_rfl⟩
  exact ⟨le_rfl,toll_nn _ _⟩

def net (c W : ℝ) : Tree :=
  { A.cut with
    b := fun v => T.b v + T.star (A.extra c W) v
    mb := T.mb.add (T.mstar (A.mextra c W))
    hb := fun v => add_nonneg (T.hb v) (sum_nonneg fun i _ => (A.extra_le c W v i).1) }

theorem mem (c W : ℝ) :
    i ∈ (A.net c W).ports v ↔ i ∈ T.ports v ∧ ¬A.drop v i := by
  change i ∈ (T.ports v).filter (A.live v) ↔ _
  exact mem_filter

theorem finite (hf : T.FiniteMean) (c W : ℝ) : (A.net c W).FiniteMean :=
  (show Integrable (fun v => (T.degree v:ℝ)) T.μ from hf).mono'
    (meas_discrete (fun i : ℕ => (i:ℝ)) (A.net c W).mdegree).aestronglyMeasurable
    (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

theorem bounded (hW : T.Bounded W) (c : ℝ) : (A.net c W).Bounded (W+N*toll c W) := by
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (toll_nn c W)
  refine ⟨add_nonneg hW.1 hn,fun v => add_le_add (hW.2.1 v) ?_,
    fun v i => (hW.2.2 v i).trans (le_add_of_nonneg_right hn)⟩
  by_cases hv : T.degree v ≤ N
  · exact (sum_le_sum (s:=T.ports v) fun i _ => (A.extra_le c W v i).2).trans
      (by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (toll_nn c W))
  erw [star,sum_eq_zero (fun i hi => show A.extra c W v i = 0 from
    ite_eq_right (mt (A.low v i hi) hv))]
  exact hn

theorem trial (hx : T.Trial c x) (W : ℝ) : (A.net c W).Trial c x :=
  ⟨hx.meas,hx.ok⟩

theorem original (hx : (A.net c W).Trial c x) : T.Trial c x :=
  ⟨hx.meas,hx.ok⟩

def charge (c W : ℝ) (x : T.V → ℝ) (v : T.V) (i : ℕ) :=
  A.extra c W v i * x v

def link (c W : ℝ) (x : T.V → ℝ) (v : T.V) (i : ℕ) :=
  if A.drop v i then toll c W*(x v + x (T.move v i)) else T.edge c x v i

def localScore (c W : ℝ) (x : T.V → ℝ) (v : T.V) :=
  T.vertex c x v + T.star (A.link c W x) v / 2

theorem charge_bound (hc : 0 < c) (hx : T.Trial c x) (W : ℝ)
    (v : T.V) (i : ℕ) (_ : i ∈ T.ports v) : |A.charge c W x v i| ≤ toll c W := by
  obtain ⟨hl,hu⟩ := A.extra_le c W v i
  rw [charge,abs_of_nonneg (mul_nonneg hl (hx.unit hc _).1)]
  exact (mul_le_of_le_one_right hl (hx.ok v).2).trans hu

theorem charge_m (hx : T.Trial c x) (W : ℝ) : T.Messages (A.charge c W x) :=
  fun i => (A.mextra _ _ i).mul hx.meas

theorem link_eq (c W : ℝ) (x : T.V → ℝ) (v : T.V) :
    T.star (A.link c W x) v = (A.net c W).star ((A.net c W).edge c x) v +
      T.star (A.charge c W x) v + T.star (T.flip (A.charge c W x)) v := by
  change _ = (∑ i ∈ (T.ports v).filter (A.live v), T.edge c x v i) + _ + _
  rw [sum_filter,star,star,star,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he : A.drop (T.move v i) (T.back v i) ↔ A.drop v i := (A.rev v i hi).symm
  simp only [link,charge,extra,flip,he,live]
  split <;> simp [*,mul_add]

end Omit
end
end Bethe.Tree

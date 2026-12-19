module

public import OddSpin.Gamma

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Refinement of finite profiles

A finite set of breakpoints is only a witness. No convention for
the value of the coefficient at a breakpoint is imposed.
-/

lemma pieces {a b : ℝ} (hab : a ≤ b) (P : ℝ → ℝ → Prop)
    {S : Set ℝ} (hs : S.Finite)
    (he : ∀ r ∈ Icc a b, P r r)
    (hj : ∀ r t u, a ≤ r → r < t → t < u → u ≤ b → P r t → P t u → P r u)
    (hp : ∀ r u, a ≤ r → r < u → u ≤ b → Disjoint (Ioo r u) S → P r u) :
    P a b := by
  have hh : ∀ C : Set ℝ, C.Finite → ∀ r u, a ≤ r → r ≤ u → u ≤ b →
     
      (∀ s v, r ≤ s → s < v → v ≤ u → Disjoint (Ioo s v) C → P s v) → P r u := by
    intro C hC
    induction C,hC using Set.Finite.induction_on with
    | empty =>
      intro r u ar ru ub h
      rcases ru.eq_or_lt with rfl|h'
      · exact he r ⟨ar,ub⟩
      exact h r u le_rfl h' le_rfl (by simp)
    | @insert t C _ _ ih =>
      intro r u ar ru ub h
      have ha (s v : ℝ) (rs : r ≤ s) (sv : s ≤ v) (vu : v ≤ u)
          (ht : t ∉ Ioo s v) : P s v := by
        refine ih s v (ar.trans rs) sv (vu.trans ub)
          (fun x y sx xy yv hc => h x y (rs.trans sx) xy (yv.trans vu)
            (disjoint_insert_right.mpr ⟨?_,hc⟩))
        exact fun ht' => ht (Ioo_subset_Ioo sx yv ht')
      by_cases ht : t ∈ Ioo r u
      · exact hj _ _ _ ar ht.1 ht.2 ub
          (ha r t le_rfl ht.1.le ht.2.le (by simp))
          (ha t u ht.1.le ht.2.le le_rfl (by simp))
      exact ha r u le_rfl ru le_rfl ht
  exact hh S hs a b le_rfl hab le_rfl hp

lemma eq_integral {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma integrable_bound {f : ℝ → ℝ} {C a b : ℝ} (hf : Measurable f) (hc : ∀ x, |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  exact (intervalIntegrable_const (c := C)).mono_fun
    hf.aestronglyMeasurable (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs]
      exact (hc x).trans (le_abs_self _))

structure Profile (B : ℝ → ℝ) : Prop where
  meas : Measurable B
  range : ∀ t, B t ∈ Icc (0:ℝ) 1

def Flat (B : ℝ → ℝ) (a b : ℝ) (m : Coeff) := ∀ r ∈ Ioo a b, B r = m.val

structure Stair (B : ℝ → ℝ) : Prop extends Profile B where
  pieces : ∃ S : Set ℝ, S.Finite ∧ ∀ a b, a < b → Disjoint (Ioo a b) S → ∃ m, Flat B a b m

variable {B C D : ℝ → ℝ} {a b t c : ℝ}

def dist₁ (a b : ℝ) (B C : ℝ → ℝ) := ∫ t in a..b, |B t-C t|

namespace Profile

lemma abs (h : Profile B) (t : ℝ) : |B t| ≤ 1 := by
  rw [abs_of_nonneg (h.range t).1]; exact (h.range t).2

lemma int (h : Profile B) (a b : ℝ) : IntervalIntegrable B volume a b :=
  integrable_bound h.meas h.abs

lemma gap (h : Profile B) (k : Profile C) (a b : ℝ) :
    IntervalIntegrable (fun t => |B t-C t|) volume a b :=
  ((h.int a b).sub (k.int a b)).abs

lemma add (h : Profile B) (k : Profile C) (a t b : ℝ) :
    dist₁ a b B C = dist₁ a t B C + dist₁ t b B C :=
  (intervalIntegral.integral_add_adjacent_intervals (h.gap k _ _) (h.gap k _ _)).symm

lemma mono (h : Profile B) (k : Profile C) (ha : a ≤ t) (_ht : t ≤ b) :
    dist₁ t b B C ≤ dist₁ a b B C := by
  rw [h.add k a t b]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha fun _ _ => abs_nonneg _)

lemma triangle (h : Profile B) (k : Profile C) (l : Profile D) (hab : a ≤ b) :
    dist₁ a b B D ≤ dist₁ a b B C + dist₁ a b C D := by
  unfold dist₁
  rw [← intervalIntegral.integral_add (h.gap k a b) (k.gap l a b)]
  exact intervalIntegral.integral_mono_on hab (h.gap l a b)
    ((h.gap k a b).add (k.gap l a b)) fun t _ => abs_sub_le _ _ _

end Profile

lemma dist₁_nonneg (B C : ℝ → ℝ) (hab : a ≤ b) : 0 ≤ dist₁ a b B C :=
  intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _

lemma dist₁_comm (a b : ℝ) (B C : ℝ → ℝ) : dist₁ a b B C = dist₁ a b C B :=
  intervalIntegral.integral_congr fun _ _ => abs_sub_comm _ _

lemma flat_dist {m n : Coeff} (hab : a ≤ b) (h : Flat B a b m) (k : Flat C a b n) :
    dist₁ a b B C = (b-a)*Leaf.delta m n := by
  unfold dist₁
  rw [eq_integral (g:=fun _ => Leaf.delta m n) hab (fun r hr => by rw [h _ hr,k _ hr]; rfl),
    intervalIntegral.integral_const,smul_eq_mul]

end
end OddSpin.Heat

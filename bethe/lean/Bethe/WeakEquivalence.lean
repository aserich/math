module
public import Bethe.WeakLimit

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Ball

namespace BallTest

variable {T S : Tree} {U : ℕ → Tree} {F : ∀ T : Tree, T.V → ℝ} {C W : ℝ} {r : ℕ}

theorem neg (h : BallTest r C F) : BallTest r C (fun T v => - F T v) where
  bound T v := by rw [abs_neg]; exact h.bound T v
  meas T := (h.meas _).neg
  cont T v ε he := by
    obtain ⟨δ,hδ,hh⟩ := h.cont T v ε he
    exact ⟨δ,hδ,fun S u h' => by
      simpa only [neg_sub_neg,abs_sub_comm] using hh S u h'⟩

def realizations (F : ∀ T : Tree, T.V → ℝ) (W : ℝ) (r : ℕ) (P : Paint) (a : ℕ) :=
  {z : ℝ | ∃ (T : Tree) (v : T.V), T.Bounded W ∧ T.code P r v = a ∧ z = F T v}

def ceilTest (F : ∀ T : Tree, T.V → ℝ) (W : ℝ) (r : ℕ) (P : Paint) (a : ℕ) :=
  sSup (realizations F W r P a)

theorem ceil_bound (h : BallTest r C F) (W : ℝ) (P : Paint) (a : ℕ) :
    |ceilTest F W r P a| ≤ |C| := by
  rcases (realizations F W r P a).eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [ceilTest,he]
  have hb (x) (hx : x ∈ realizations F W r P a) : |x| ≤ |C| := by
    obtain ⟨T,v,_,_,rfl⟩ := hx
    exact (h.bound T v).trans (le_abs_self _)
  have hu : ∀ x ∈ realizations F W r P a, x ≤ |C| :=
    fun x hx => (le_abs_self _).trans (hb x hx)
  exact abs_le.mpr ⟨(abs_le.mp (hb z hz)).1.trans (le_csSup ⟨|C|,hu⟩ hz),
    csSup_le ⟨z,hz⟩ hu⟩

theorem ceil_dom (h : BallTest r C F) (hW : T.Bounded W) (P : Paint) (v : T.V) :
    F T v ≤ ceilTest F W r P (T.code P r v) := by
  refine le_csSup (s:=realizations F W r P (T.code P r v)) ?_ ⟨T,v,hW,rfl,rfl⟩
  refine ⟨C,?_⟩
  rintro _ ⟨S,u,_,_,rfl⟩
  exact (le_abs_self _).trans (h.bound S u)

theorem ceil_limit (h : BallTest r C F) (hW : T.Bounded W) {P : ℕ → Paint}
    (hP : ∀ n, (P n).Fine W (bias n)) (v : T.V) :
    Tendsto (fun n => ceilTest F W r (P n) (T.code (P n) r v)) atTop (𝓝 (F T v)) := by
  refine tendsto_order.mpr ⟨fun z hz => Eventually.of_forall fun n =>
    hz.trans_le (h.ceil_dom hW _ _),fun z hz => ?_⟩
  obtain ⟨y,h₁,h₂⟩ := exists_between hz
  obtain ⟨δ,hδ,hh⟩ := h.cont T v _ (sub_pos.mpr h₁)
  filter_upwards [bias_lim.eventually (gt_mem_nhds hδ)] with n hn
  refine lt_of_le_of_lt (csSup_le ⟨_,T,v,hW,rfl,rfl⟩ ?_) h₂
  rintro _ ⟨S,u,hs,he,rfl⟩
  have hp := close_of_code he.symm (P:=P n) (δ:=δ)
    (fun x hx y hy k => (hP n x hx y hy k).trans hn) hW hs
  have ha := (abs_lt.mp (hh S u hp)).1
  linarith

theorem ceil_integral (h : BallTest r C F) (hW : T.Bounded W) (P : Paint) :
    (∫ v, F T v ∂T.μ) ≤ T.test P r (ceilTest F W r P) :=
  integral_mono (int_bound (h.meas T) (h.bound T))
    (int_bound (meas_discrete (ceilTest F W r P) (T.mcode P r))
      (fun _ => h.ceil_bound W P _)) (h.ceil_dom hW P)

theorem integral_limit (h : BallTest r C F) (hW : T.Bounded W) {P : ℕ → Paint}
    (hP : ∀ n, (P n).Fine W (bias n)) :
    Tendsto (fun n => T.test (P n) r (ceilTest F W r (P n))) atTop (𝓝 (∫ v, F T v ∂T.μ)) :=
  tendsto_integral_of_dominated_convergence (μ:=T.μ)
    (F:=fun n v => ceilTest F W r (P n) (T.code (P n) r v))
    (fun _ => |C|) (fun n =>
      (meas_discrete _ (T.mcode (P n) r)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun _ => by rw [Real.norm_eq_abs];exact h.ceil_bound W _ _)
    (Eventually.of_forall (h.ceil_limit hW hP))

end BallTest

variable {T S : Tree} {U : ℕ → Tree} {F : ∀ T : Tree, T.V → ℝ} {C W : ℝ} {r : ℕ}

theorem Local.weak (h : T.Local U W) (hW : T.Bounded W) (hU : ∀ n, (U n).Bounded W) :
    T.Weak U := by
  intro r C F hF
  choose P hP hO using fun n => h (bias n) (bias_pos n)
  have h₁ := (hF.neg.integral_limit hW hP).neg
  simp only [integral_neg,neg_neg] at h₁
  refine two_limits h₁ (hF.integral_limit hW hP)
    (fun n => ((hO n).bounded r _ (hF.neg.ceil_bound W (P n))).neg)
    (fun n => (hO n).bounded r _ (hF.ceil_bound W (P n))) ?_
    (fun n i => hF.ceil_integral (hU i) _)
  intro n i
  have he := neg_le_neg (hF.neg.ceil_integral (hU i) (P n))
  simpa only [integral_neg,neg_neg] using he

theorem local_iff_weak (hW : T.Bounded W) (hU : ∀ n, (U n).Bounded W) :
    T.Local U W ↔ T.Weak U := ⟨fun h => h.weak hW hU,fun h => h.local W⟩

end
end Bethe.Tree

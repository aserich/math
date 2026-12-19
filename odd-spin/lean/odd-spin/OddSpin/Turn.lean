module
public import OddSpin.Slice

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Displacement of a BV path under a bounded time change -/

open Set intervalIntegral
variable {m d r : ℝ} {f v u : ℝ → ℝ}

lemma moving_column (hf : Test f) (hu : Measurable u)
    (h : ∀ t, |u t-t| ≤ d)
    (h₀ : ∀ t, 0 ≤ v t) (h₁ : ∀ t, v t ≤ r)
    (hv : ∀ s t, s ≤ t → |f t-f s| ≤ v t-v s) :
    (∫ t, |f (u t) - f t| ∂Replica.unit) ≤ r*(2*d) := by
  have hm : Monotone v := fun s t hh => sub_nonneg.mp ((abs_nonneg _).trans (hv _ _ hh))
  have hd := (abs_nonneg _).trans (h 0)
  have hi : IntervalIntegrable (fun t => v (t+d)) volume 0 1 :=
    (show Monotone (fun t => v (t+d)) from fun _ _ hh => hm (by gcongr)).intervalIntegrable
  have hj : IntervalIntegrable (fun t => v (t+ -d)) volume 0 1 :=
    (show Monotone (fun t => v (t+ -d)) from fun _ _ hh => hm (by gcongr)).intervalIntegrable
  have H : ∀ t, |f (u t)-f t| ≤ v (t+d) - v (t+ -d) := by
    intro t
    have h' := abs_le.mp (h t)
    rcases le_total t (u t) with hh|hh
    · exact (hv _ _ hh).trans (sub_le_sub (hm (by linarith)) (hm (by linarith)))
    rw [abs_sub_comm]
    exact (hv _ _ hh).trans (sub_le_sub (hm (by linarith)) (hm (by linarith)))
  have hk : (∫ t, |f (u t)-f t| ∂Replica.unit) ≤ (∫ t in (0:ℝ)..1, v (t+d)-v (t+ -d)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_mono (((hf.comp hu).int _).sub (hf.int _)).abs (hi.sub hj).1 H
  refine hk.trans ?_
  rw [intervalIntegral.integral_sub hi hj,integral_comp_add_right,integral_comp_add_right,
    zero_add,zero_add]
  have htop : (∫ t in 1 + -d..1+d, v t) ≤ r*(2*d) := by
    have hb := norm_integral_le_of_norm_le_const (f:=v) (a:=1 + -d) (b:=1+d)
      (C:=r) fun t _ => by rw [Real.norm_eq_abs,abs_of_nonneg (h₀ t)]; exact h₁ t
    rw [show 1+d-(1+ -d) = 2*d by ring,abs_of_nonneg (by positivity : 0 ≤ 2*d),
      Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans hb
  have hl : 0 ≤ ∫ t in -d..d, v t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => h₀ t
  have link (s t w : ℝ) :
      (∫ x in s..t, v x) + (∫ x in t..w, v x) = ∫ x in s..w, v x :=
    integral_add_adjacent_intervals hm.intervalIntegrable hm.intervalIntegrable
  linarith only [link (-d) d (1+d),link (-d) (1+ -d) (1+d),hl,htop]

lemma moving_split {T U : Shape} {n : ℕ} {ms : List ℝ} {S : Team} {W : ℝ → Shape}
    (hw : Slice T U W) (hg : Measurable W) (ht : Valid n T)
    (hh : Valid n U) (hle : T ≤ U) (hu : Measurable u) (h : ∀ t, |u t-t| ≤ d)
    (x : Spin ms) (hm : Levels m ms) (hs : smallSet n S) :
    (∫ t, |readout x (W (u t)) S - readout x (W t) S| ∂Replica.unit) ≤ (n:ℝ)^3*(2*d) :=
  moving_column ((test_reads x _ hs).test.comp hg) hu h (fun t => account_nn T U t x S)
    (fun t => (cost_le ht hh hle t x hm hs).trans (balance_bd _ hs _))
    (fun _ _ he => slice_variation hw he x hm S)


end
end OddSpin.Layer

module
public import Erasure.Cost

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}
variable {X : Type} [TopologicalSpace X] {E : Eval X}
    {f : X → ℝ}

theorem passing (r : Mean E) (D : ℕ → X → ℝ) (hc : ∀ i, Continuous (D i))
    (hb : ∀ i x, ‖D i x‖ ≤ coeff i) (hs : ∀ x, HasSum (fun i => D i x) (f x)) :
    Continuous f ∧ HasSum (fun i => E (D i)) (E f) := by
  have hu := tendstoUniformly_tsum (f := D) coeff_sum hb
  have hz : (fun x => ∑' i, D i x) = f := funext fun x => (hs x).tsum_eq
  have hf : Continuous f := hz ▸ continuous_tsum hc coeff_sum hb
  rw [hz] at hu
  refine ⟨hf, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hu _ (half_pos hε)] with s h
  have hp := r.bound (hf.sub (continuous_finsetSum s fun i _ => hc i))
    (c := ε/2) (fun x => (Real.dist_eq _ _).symm.trans_le (h x).le)
  change |E (fun x => f x - ∑ i ∈ s, D i x)| ≤ ε/2 at hp
  rw [r.sub hf (continuous_finsetSum s fun i _ => hc i),r.sum s (fun i _ => hc i)] at hp
  rw [dist_comm,Real.dist_eq]
  exact hp.trans_lt (half_lt_self hε)

theorem weight_average (l : Mean E) {F : ℕ → X → ℝ}
    (hw : ∀ x, Weight (fun i => F i x)) (hc : ∀ i, Continuous (F i)) :
    Weight (fun i => E (F i)) := by
  refine ⟨fun i => ⟨l.pos (hc i) (fun x _ => ((hw x).unit i).1),?_⟩,
    fun i j h => l.mono (hc i) (hc j) fun x => (hw x).mono h⟩
  exact (l.mono (hc i) continuous_const (fun x => ((hw x).unit i).2)).trans_eq (l.const _)

theorem wt (l : Mean E) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Weight (fun i => E (fun x => rem (f x) i)) :=
  weight_average (F := fun i x => rem (f x) i) l (fun x => Weight.rem (hb x))
    (fun _ => continuous_const.sub (hf.pow _))

theorem average_bill (l : Mean E) (r : Weight q) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ 1) :
    Continuous (fun x => bill q (f x)) ∧ E (fun x => bill q (f x)) =
    amount (fun i => q i * E (fun x => rem (f x) i)) := by
  have hc (i) : Continuous fun x => rem (f x) i := continuous_const.sub (hf.pow _)
  let D := fun i x => coeff i*q i*rem (f x) i
  have he (i x) : ‖D i x‖ ≤ coeff i := by
    have hu := (r.mul (Weight.rem (hb x))).unit i
    unfold D
    rw [mul_assoc,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (coeff_pos i).le hu.1)]
    exact mul_le_of_le_one_right (coeff_pos i).le hu.2
  obtain ⟨ha,hb'⟩ := passing (f := fun x => bill q (f x)) l D
    (fun i => continuous_const.mul (hc i)) he (fun x => bill_sum r (hb x))
  refine ⟨ha,hb'.unique ?_⟩
  refine (r.mul (wt l hf hb)).sum.congr_fun fun i => ?_
  unfold D
  rw [l.left _ (hc i),mul_assoc]

theorem bill_ct (r : Weight q) : Continuous (fun p : Bias => bill q (mag p)) :=
  (average_bill (point_mean fair) r mag_ct mag_bound).1


end
end OnePool.Erasure

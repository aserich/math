module
public import OnePool.Even

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {X : Type} [TopologicalSpace X] {E : Eval X}
  {f : X → ℝ} {k : ℕ}

theorem averaged (r : Mean E) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    HasSum (fun n => coeff n * E (fun x => mon n (f x))) (E (fun x => divFair (f x))) := by
  let G := fun n x => coeff n * mon n (f x)
  have he (n) : Continuous (G n) := continuous_const.mul (hf.pow _)
  have hu := tendstoUniformly_tsum (f := G) coeff_sum (fun n x => mon_bound (hb x) n)
  have hz : (fun x => ∑' n, G n x) = fun x => divFair (f x) :=
    funext fun x => (series (hb x)).tsum_eq
  have hc : Continuous fun x => divFair (f x) := hz ▸
    continuous_tsum he coeff_sum (fun n x => mon_bound (hb x) n)
  rw [hz] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hu _ (half_pos hε)] with s h
  have hp := r.bound (hc.sub (continuous_finsetSum s fun i _ => he i))
    (c := ε/2) (fun x => (Real.dist_eq _ _).symm.trans_le (h x).le)
  change |E (fun x => divFair (f x) - ∑ i ∈ s, G i x)| ≤ ε/2 at hp
  rw [r.sub hc (continuous_finsetSum s fun i _ => he i),r.sum s (fun i _ => he i)] at hp
  have hm (n) : E (G n) = coeff n * E (fun x => mon n (f x)) :=
    r.left _ (hf.pow _)
  simp_rw [hm] at hp
  rw [dist_comm,Real.dist_eq]
  exact hp.trans_lt (half_lt_self hε)

theorem split_product {D : Fin k → Eval X} (hd : ∀ i, Mean (D i))
    (g : Fin k → X → ℝ) (hg : ∀ i, Continuous (g i)) :
    tensor D (fun u => ∏ i, g i (u i)) = ∏ i, D i (g i) := by
  induction k with
  | zero => simp [tensor]
  | succ k ih =>
    rw [tensor,Fin.prod_univ_succ]
    have hm : Mean (tensor (Fin.tail D)) := tensor_mean fun i => hd i.succ
    have hc : Continuous fun u : Fin k → X => ∏ i, g i.succ (u i) :=
      continuous_finsetProd _ fun i _ => (hg i.succ).comp (continuous_apply i)
    simp only [Fin.prod_univ_succ (n := k),Fin.cons_zero,Fin.cons_succ]
    simp_rw [hm.left _ hc]
    rw [(hd 0).right _ (hg 0)]
    exact congrArg (D 0 (g 0) * ·) (ih (D := Fin.tail D)
      (fun i => hd i.succ) (Fin.tail g) fun i => hg i.succ)


end
end OnePool

import Selection.Erasure

/-! Exact site and edge values for the erasure family. -/
open Selection Selection.Optimizers Real Finset Filter Topology
noncomputable section
namespace Sparse.Potts
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {d s r : ℝ}
local notation "p₀" => Dist.uniform Q
local notation "q₀" => (Fintype.card Q : ℝ)
local notation "W₀" => table Q 2 1

theorem hard_truth (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] :
    truth (Dist.uniform Q) (table Q 2 1) = log (Fintype.card Q) := by
  have he : table Q 2 1 = Edges.table (Edges.symmetric Q 1) := by
    funext z
    rw [equality_table,Edges.table,SBM.symmetric_value]
    simp [SBM.withinWeight]
  rw [he]
  have hu : truth (Dist.uniform Q) (Edges.table (Edges.symmetric Q 1)) = SBM.oneEdge Q 1 :=
    SBM.phi_mean 1 (0:Fin 2) 1 (by decide)
  rw [hu]
  simp [SBM.oneEdge,SBM.withinWeight]

omit [DecidableEq Q] in
theorem prior_entropy (Q : Type) [Fintype Q] [Nonempty Q] :
    entropy (Dist.uniform Q) = log (Fintype.card Q) := by
  change -(Dist.uniform Q).E (fun _ => log (Fintype.card Q:ℝ)⁻¹) = _
  rw [Selection.Dist.const,log_inv,neg_neg]

theorem charge_one (i : Q) :
    (p₀).E (fun j => phi (factor 1 i j)) = log q₀ := by
  rw [pair_divergence]
  have h : q₀ ≠ 0 := by positivity
  simp [divergence,phi]

theorem erase_energy (hr : r ∈ Set.Icc (0:ℝ) 1) :
    energy W₀ (erase Q r) = r^2 * log q₀ := by
  let μ := erase Q r
  have hh : cross W₀ μ μ = 2 * av μ (fun x => probe μ (message 1 x)) := by
    simp [cross,Fin.sum_univ_two,batch,first,second,Fin.cons_zero,two_mul]
  have hu : probe μ 1 = 0 := by
    have h (x : Selection.Dist Q) : ridge 1 x = 0 := by
      rw [ridge,show x.E 1 = 1 from x.const _];norm_num [phi]
    rw [probe,funext h,av_const]
  have he (i : Q) : probe μ (factor 1 i) = r * log q₀ := by
    rw [probe,erase_eval hr (ridge_p _)]
    simp only [ridge,average,Selection.Dist.atom_E,charge_one]
    norm_num [phi]
  rw [cross_self,erase_eval hr (f:=fun x => probe μ (message 1 x))
    ((probe_ct μ).comp (message_ct 1))] at hh
  simp only [constant,hu,atom_msg,he,Selection.Dist.const,Nat.cast_ofNat] at hh
  change energy W₀ μ = _
  linarith

theorem seed_cost (hs : 0 ≤ s) :
    cost p₀ (seed Q s) = (s-(1-exp (-s)))*log q₀ := by
  have h := (seed_valid hs).cloud_entropy p₀
  have hx : 1-exp (-s) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)),by linarith [exp_pos (-s)]⟩
  have ha (i : Q) : entropy (atom i) = 0 := by simp [entropy,Selection.Dist.atom_E,atom_apply]
  have hm (i : Q) : (p₀).E (fun j => phi (factor 1 j i)) = log q₀ := by
    have he (j : Q) : factor 1 j i = factor 1 i j := by simp [factor,eq_comm]
    simp only [he,charge_one]
  rw [seed_update hs,erase_eval hx entropy_ct,prior_entropy] at h
  simp only [ha,known,seed,Pi.smul_apply,smul_eq_mul,draw,hm,Selection.Dist.const] at h
  unfold seed
  linarith

theorem erase_value (hs : 0 ≤ s) (hd : 0 ≤ d) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (he : step s d r = r) :
    value p₀ W₀ (d/2) (seed Q s) (erase Q r) =
      (s+d*r-r-d/2*r^2)*log q₀ := by
  have h := seed_valid (Q:=Q) (add_nonneg hs (mul_nonneg hd hr.1))
  have ha := mul_nonneg hd (sub_nonneg.mpr hr.2)
  have hc : cost p₀ (seed Q (s+d*r) + dummy Q (d*(1-r))) = cost p₀ (seed Q (s+d*r)) := by
    exact h.observe_dummy ha growth_score _
  unfold step at he
  rw [value,erase_energy hr,(seed_match d s hr).cost_eq
    ((seed_valid hs).plus (messages_valid (cap Q) table_box (by positivity) _)),
    hc,seed_cost (add_nonneg hs (mul_nonneg hd hr.1)),he]
  push_cast
  ring

end Sparse.Potts

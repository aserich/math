module
public import OnePool.ParityReliability

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}


theorem closed_sym : IsClosed {z | SymmetricLaw z} := by
  unfold SymmetricLaw
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun f => ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun hf =>
    isClosed_eq (av_ct (hf.comp (permute_ct OnePool.flip))) (av_ct hf)

theorem perfect_sym : SymmetricLaw perfect := by
  intro f hf
  have he (v : Bool) : permute OnePool.flip (Selection.atom v) = Selection.atom (!v) := by
    apply mag_inj
    rw [flip_mag,mag,mag,Selection.Dist.atom_E,Selection.Dist.atom_E]
    cases v <;> simp [bit]
  rw [perfect,lawSum_av _ _ _ (hf.comp (permute_ct _)),lawSum_av _ _ _ hf]
  simp only [av_pure,Function.comp_apply,he,fair_E]
  simp
  ring

theorem perfect_bh : bh perfect = 0 := by
  rw [bh,perfect,lawSum_av _ _ _ af_ct]
  refine (fair.eq (g:=fun _ => 0) fun i => ?_).trans (fair.const _)
  rw [av_pure,affinity,mag,Selection.Dist.atom_E]
  cases i <;> simp [bit]

theorem unique_perfect (hs : SymmetricLaw x) (h : bh x = 0) : x = perfect := by
  have he : affinity =ᵐ[(x : Measure Bias)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => (between _).1) (av_int x af_ct)).mp h
  apply moment_ext hs perfect_sym
  intro i
  rw [perfect_moment,OnePool.moment,← av_const x 1]
  refine integral_congr_ae ?_
  filter_upwards [he] with p hp
  have hz : mag p ^ 2 = 1 := by
    have := Real.sq_sqrt (sub_nonneg.mpr (sq_le_one' (mag_bound p)))
    change √(1 - mag p ^ 2) = 0 at hp
    rw [hp] at this
    linarith
  change mag p ^ (2*(i+1)) = 1
  rw [pow_mul,hz,one_pow]

theorem bh_converges {w : ℕ → Belief} (hs : ∀ i, SymmetricLaw (w i))
    (h : Tendsto (fun n => bh (w n)) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 perfect) := by
  apply isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => Set.mem_univ _)
  intro x _ hx
  obtain ⟨ψ,hψ,hx⟩ := hx.tendsto_subseq
  exact unique_perfect (closed_sym.mem_of_tendsto hx (Eventually.of_forall fun i => hs _))
    (tendsto_nhds_unique (((av_ct af_ct).tendsto x).comp hx) (h.comp hψ.tendsto_atTop))

variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)

def basin (L : Rate Bool) (x : Belief) :=
  Tendsto (fun n => (P.B (fun _ => L))^[n] x) atTop (𝓝 perfect)

/-- Local stability with an explicit open ball in the Bhattacharyya
parameter. All variable degrees are at least two. -/
theorem neighborhood (hL : Chan L a) (hv : ∀ i, 2 ≤ P.v i)
    (hs : ∀ z, SymmetricLaw (P.B (fun _ => L) z))
    (hl : kappa P * bh (out fair L) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, SymmetricLaw z → bh z ≤ ε → basin P L z := by
  let c := kappa P * bh (out fair L)
  let r := (1+c)/2
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (two_nn P) (rho_nn P)) (bh_range _).1
  have hr : r < 1 := by unfold r c;linarith
  have hr' : 0 ≤ r := by unfold r;positivity
  have hi : c < r := by change c < 1 at hl; unfold r;linarith
  let ε := (r-c)/(rho P ^ 2 + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr hi) (by positivity)
  have ht : c + rho P ^ 2 * ε ≤ r := by
    have eq : ε * (rho P ^ 2 + 1) = r-c :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨ε,he,?_⟩
  intro z hz h
  let f := P.B (fun _ => L)
  have hstep (n : ℕ) : bh (f^[n] z) ≤ r^n * ε := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      have hδ := ih.trans (mul_le_of_le_one_left he.le (pow_le_one₀ hr' hr.le))
      refine (contraction P hL hv _).trans (mul_le_mul ?_ ih (bh_range _).1 hr')
      exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ (sq_nonneg _))) ht
  apply bh_converges (w:=fun n => f^[n] z)
  · intro i
    cases i with
    | zero => exact hz
    | succ i => rw [Function.iterate_succ_apply']; exact hs _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => (bh_range _).1) hstep
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr' hr).mul_const ε
end Stability
end Codes.Density

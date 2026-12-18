module
public import Incidence.ErasureSites

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC
open Codes.Density Codes.Density.Xor
variable {k d m : ℕ} {u : ℝ} {x : Fin k → ℝ}


theorem supported_maximum [NeZero d] {Y : Type} [DecidableEq Y]
    {P : Profile Bool Y d m k} {b : ℝ} (l : P.Good b)
    (hs : Restricted P.model P.tag (Affine.corners k)) :
    ∃ μ ∈ Affine.corners k, P.step 1 μ = μ ∧
      (∀ ν, P.step 1 ν = ν → P.uncertainty 1 ν ≤ P.uncertainty 1 μ) ∧
      Tendsto P.posteriorEntropy atTop (𝓝 (P.uncertainty 1 μ)) := by
  have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨c,hc⟩ := l.ready.sound.maximum (stage_allowed Bool k l.ready.ge ht)
  obtain ⟨μ,hz,hμ,he⟩ := l.ready.maximum_on hs (Affine.closed _) hc
  rw [l.recursion ht] at hμ
  have hm (ν) (hν : P.step 1 ν = ν) : P.uncertainty 1 ν ≤ P.uncertainty 1 μ := by
    have hu := hc.le (show B P.model (stage Bool k 1) ν = ν by rw [l.recursion ht,hν])
    rw [l.entropy_value ht hν,l.entropy_value ht hμ,Profile.value,Profile.value,
      ← l.objective ht,← l.objective ht,he]
    exact add_le_add_right (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)) _
  refine ⟨μ,hz,hμ,hm,?_⟩
  obtain ⟨C,hC,_,hlim⟩ := l.uncertainty_formula
  obtain ⟨ν,hν,hj,hle⟩ := hC 1 ht
  have hx : C 1 = P.uncertainty 1 μ := le_antisymm
    (hj ▸ hm ν ((l.identity_iff ht).mp hν)) (hle μ ((l.identity_iff ht).mpr hμ))
  rwa [hx] at hlim

variable (v : Fin k → Fin d) (w : Fin k → Fin m) {p : Fin d → ℝ}

theorem de_sym (hp : p ∈ Cube d) (μ : MET.State k) (i) :
    SymmetricLaw (MET.DE v w id (signals hp) μ i) := by
  let D := keepFor v (broadcast w μ) (v i)
  have hc := keep_chan v (by norm_num : (1:ℝ) ≤ 2) (broadcast_chan w μ) (v i)
  have hi (j) : Invariant complement (omitAt D i j) := by
    by_cases hj : j = i
    · rw [hj,omitAt,Function.update_self]
      exact blank_invariant _
    rw [omitAt,Function.update_of_ne hj]
    unfold D keepFor
    split
    · exact hard_invariant (check_mem.mpr rfl) _
    exact blank_invariant _
  rw [at_edge,hole]
  exact symmetric_output ((local_block _).both
    (stack_chan (by norm_num) (omit_chan (by norm_num) hc i)))
    ((local_sym (Erasure.bec_sym _)).both (stack_invariant hi))

theorem inject {y : Fin k → ℝ} (hx : x ∈ Cube k) (hy : y ∈ Cube k)
    (h : profile hx = profile hy) : x = y := by
  funext i
  have he := congrArg (fun z => OnePool.moment (z i) 0) h
  simp only [reliability] at he
  linarith

theorem scalar_fixed (hp : p ∈ Cube d) {μ : MET.State k} (h : μ ∈ Affine.corners k)
    (hμ : MET.DE v w id (signals hp) μ = μ) :
    ∃ x, ∃ hx : x ∈ Cube k, μ = profile hx ∧ update v w p x = x := by
  let z i := 1 - OnePool.moment (μ i) 0
  have hz : z ∈ Cube k := (cube_iff z).mpr fun i =>
    ⟨sub_nonneg.mpr (moment_range _ _).2,sub_le_self _ (moment_range _ _).1⟩
  have eq : μ = profile hz := by
    funext i
    have hs := de_sym v w hp μ i
    rw [hμ] at hs
    refine moment_ext hs (bec_flip _) fun j => ?_
    rw [h i j,reliability]
    unfold z
    ring
  refine ⟨_,hz,eq,?_⟩
  rw [eq,de_bec] at hμ
  exact inject _ _ hμ


theorem energy (hp : p ∈ Cube d) (hx : x ∈ Cube k) :
    (MET.graph v w id (signals hp)).uncertainty 1 (profile hx) / log 2 = value v w p x / d := by
  rw [MET.objective v w id (signals hp) (profile hx) (q:=fun _ => fair) (fun i => bec_mean (pack hx i)),bits]

def achievable (p : Fin d → ℝ) :=
  {z | ∃ x ∈ Cube k, update v w p x = x ∧ value v w p x = z}

/-- Scalar erasure formula for any finite base matrix. The value counts bits
per base copy. No exchangeability between parallel incidences is required. -/
theorem erasure_formula [NeZero d] (hp : p ∈ Cube d) :
    ∃ z, IsGreatest (achievable v w p) z ∧
        Tendsto (fun n => MET.codeEntropy v w id (signals hp) n / log 2) atTop (𝓝 (z / d)) := by
  have ha := Affine.good v w id (pack hp)
  obtain ⟨μ,hz,hμ,hm,hl⟩ :=
    supported_maximum ha (Affine.restricted v w id (pack hp))
  have hs : MET.DE v w id (signals hp) μ = μ := by rw [← MET.update];exact hμ
  obtain ⟨x,hx,rfl,hf⟩ := scalar_fixed v w hp hz hs
  refine ⟨_,⟨⟨x,hx,hf,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨y,hy,hu,rfl⟩
    have hu' : (MET.graph v w id (signals hp)).step 1 (profile hy) = profile hy := by
      rw [MET.update,de_bec]
      exact funext fun i => congrArg becLaw (Subtype.ext (congrFun hu i))
    have hle := div_le_div_of_nonneg_right (hm _ hu') (show 0 ≤ log 2 by positivity)
    change (MET.graph v w id (signals hp)).uncertainty 1 (profile hy) / log 2 ≤
      (MET.graph v w id (signals hp)).uncertainty 1 (profile hx) / log 2 at hle
    rw [energy,energy] at hle
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)) : 0 < (d:ℝ))).mp hle
  have he := MET.dither_identity v w id (signals hp) ha.ge (fun i => (ha.obs i).toChan)
  rw [MET.zero_syndrome v w id (signals hp) (fun i => local_sym (Erasure.bec_sym _))] at he
  rw [← he,← energy v w hp hx]
  exact hl.div_const _
end Codes.BEC

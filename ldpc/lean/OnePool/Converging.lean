import OnePool.MeasurableApprox
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density

variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}
variable {Y : Type} [MeasurableSpace Y]
variable (W : A → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]

namespace Growth
variable {D : ℕ → Lists V K} {C : Counts V K}

/-- The BMS formula at limiting proportions. The multiplier can be
constant 1; convergence of the number of copies is not assumed. -/
theorem bms (g : Growth D C) (hs : ∀ i, Sym (W i)) :
    let P := C.data
    let L := exactObs W
    ∃ x, SymmetricLaw x ∧ P.B L x = x ∧
      (∀ y, P.bethe L y ≤ P.bethe L x) ∧
      ∀ s : ℕ → ℕ, (∀ n, 0 < s n) →
        Tendsto (fun n => codeEntropy ((D n).profile L) (s n)) atTop (𝓝 (P.bethe L x)) := by
  choose x hsym hfix hmax hlim using fun r => finite_bms (approx_ok W r)
    (fun i => invariant _ (hs i) r) g
  obtain ⟨a,r,hr,hx⟩ := CompactSpace.tendsto_subseq x
  have ht := hr.tendsto_atTop
  have hv := C.data.uniform_value W
  have hp := moving hv (fun n => C.data.bethe_ct (approx W n)
    (fun i => (approx_ok W n i).toChan)) ht hx
  refine ⟨a,?_,?_,?_,fun s h => ?_⟩
  · intro f hf
    exact tendsto_nhds_unique_of_eventuallyEq (((av_ct (hf.comp (permute_ct _))).tendsto _).comp hx)
      (((av_ct hf).tendsto _).comp hx) (Eventually.of_forall fun i => hsym (r i) f hf)
  · apply av_ext
    intro f hf
    have hu := C.data.B_uniform W hf
    have hg := moving hu (fun n => (av_ct hf).comp
      (C.data.B_ct (approx W n) (fun i => (approx_ok W n i).toChan))) ht hx
    exact tendsto_nhds_unique_of_eventuallyEq hg (((av_ct hf).tendsto _).comp hx)
      (Eventually.of_forall fun i => congrArg (fun p => av p f) (hfix (r i)))
  · intro y
    exact le_of_tendsto_of_tendsto' ((hv.tendsto_at y).comp ht) hp (fun n => hmax (r n) y)
  · exact exchange (g:=fun j => C.data.bethe (approx W j) (x j))
      (match_uniform W D s).1 (fun j => hlim j s h) ht hp

end Growth

/-- Use each bit and check of a degree list as its own type. -/
def specified {d m k : ℕ} [NeZero k] [NeZero d]
    (v : Fin k → Fin d) (w : Fin k → Fin m) :
    Lists (fun a => (atCheck v a).card) (fun r => (atCheck w r).card) :=
  ⟨d,m,k,id,id,v,w,fun _ => rfl,fun _ => rfl⟩

namespace Repeated
variable {d m k : ℕ} [NeZero d] [NeZero k]
variable (v : Fin k → Fin d) (w : Fin k → Fin m)
  (U : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (U i x)]

/-- Simple matchings without any restriction on the BMS output space. -/
theorem simple_transfer (hs : ∀ i, Sym (U i)) {a : ℝ}
    (ht : Tendsto (codeEntropy (design v w (exactChannel U))) atTop (𝓝 a)) :
    Tendsto (fun n => Simple.average (Simple.simple (fun _ : Fin k => ()) v w n)
      (givenWiring (design v w (exactChannel U))) / n / d) atTop (𝓝 a) := by
  let D := specified v w
  have hm := match_uniform U (fun _ => D) id
  choose x _ _ _ hl using fun r => code_formula (Coding.binary v w U hs r)
  have he (r) := Simple.code_limit (Coding.binary v w U hs r) (hl r)
  let c := fun j => functional (design v w (coarse U j)) (x j)
  have hv := value_uniform v w U
  obtain ⟨b,r,hr,hx⟩ := CompactSpace.tendsto_subseq x
  have hp := moving hv (functional_ct v w U hs) hr.tendsto_atTop hx
  have hu := exchange (g:=c) hm.1 hl hr.tendsto_atTop hp
  rw [tendsto_nhds_unique ht hu]
  exact exchange (g:=c) hm.2 he hr.tendsto_atTop hp

/-- Both sides of the entropy formula in bits per variable, simple or unrestricted. -/
theorem theorem_one (hs : ∀ i, Sym (U i)) :
    let P := design v w (exactChannel U)
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y / log 2 ≤ functional P x / log 2) ∧
      Tendsto (fun n => codeEntropy P n / log 2) atTop (𝓝 (functional P x / log 2)) ∧
      Tendsto (fun n => Simple.average (Simple.simple P.tag v w n)
        (givenWiring P) / n / d / log 2) atTop (𝓝 (functional P x / log 2)) := by
  obtain ⟨x,hx,hb,hm,hl⟩ := Coding.bms v w U hs
  have hn := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have ht := hl.mul_const (log 2)
  simp only [div_mul_cancel₀ _ hn] at ht
  exact ⟨x,hx,hb,hm,hl,(simple_transfer v w U hs ht).div_const _⟩

end Repeated
end Codes.Density

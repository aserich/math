import Incidence.MultiEdge
import Incidence.Condition
open Selection Sockets Finset Filter Topology MeasureTheory OnePool Real
noncomputable section
namespace Codes.MET
open Codes.Compare Codes.Simple
variable {Y : Type} [DecidableEq Y] {k d m n : ℕ}

variable (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
    {Z : Fin d → Type} [∀ i, MeasurableSpace (Z i)]
    (K : ∀ i, Bool → Measure (Z i)) [∀ i x, IsProbabilityMeasure (K i x)]


/-- Conditional transmission and the symmetric zero-syndrome limit on
simple incidence graphs. Conditioning keeps the variable and check types. -/
theorem simple_protograph :
    let U := channels K
    let P := graph v w tag U
    ∃ z, optimizer v w tag U z ∧
      Tendsto (fun n => Simple.average (simple tag v w n)
        (onWire P.model) / n / d / log 2) atTop (𝓝 z) ∧
      Tendsto (fun n => Simple.average (simple tag v w n)
        (fun e => (iid P.model.prior n).E (transmitted v w tag U e)) /
          n / d / log 2) atTop (𝓝 z) ∧
      ((∀ i, Channel.Sym (K i)) →
       Tendsto (fun n => Simple.average (simple tag v w n)
         (givenCode v w tag U) / n / d / log 2) atTop (𝓝 z)) := by
  let U := channels K
  let P := graph v w tag U
  have hu (i) : Approximable (U i) 2 := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using! output (K i)
  have hc : Chan P.model.localObs (2^d) := testRow_chan (by norm_num) fun i => (hu i).1
  have hf : Chan P.model.factor (2^m) :=
    stack_chan (by norm_num : (1:ℝ) ≤ 2) fun r => (hard_block _).toChan
  have he (n) (e : Design n tag) :
      onWire P.model e = (iid P.model.prior n).E (transmitted v w tag U e) := by
    have hl := stack_chan hc.ge fun i : Fin n => hc.lift_map (fun x : Words n d => x i)
    have hr := stack_chan hf.ge fun i : Fin n => hf.lift_map (readRow P.model e i)
    have hs : Sound P.model (max (2^d) (2^m)) :=
      ⟨hc.grow (le_max_left _ _),hf.grow (le_max_right _ _),routes_sym tag⟩
    unfold onWire remaining
    rw [(net_chan hs e).out_test (iid P.model.prior n) entropy_ct]
    exact dither translate _ (iid_uniform v w tag U) (kernel_ne v w tag U e)
      (kernel_mem v w tag U e) hl hr (fibre v w tag U e)
  obtain ⟨_,_,hd,hs⟩ := profile_measurable
    (admissible v w tag U le_rfl fun i => (hu i).1) hu
    (fun j => atomic (hard_block _))
  obtain ⟨z,hz,hp,_⟩ := protograph v w tag K
  have hg := hs.div_const (log 2)
  rw [tendsto_nhds_unique (hd.div_const (log 2)) hp] at hg
  refine ⟨z,hz,hg,?_,fun h => ?_⟩
  · exact hg.congr fun n => congrArg
      (fun f => Simple.average (simple tag v w n) f / n / d / log 2) (funext (he n))
  have hid (n) (e : Design n tag) : onWire P.model e = givenCode v w tag U e := by
    rw [he]
    refine ((iid P.model.prior n).eq (g:=fun _ => givenCode v w tag U e)
      (fun z => ?_)).trans ((iid P.model.prior n).const _)
    have hi : pull (stack (observed P.model)) (translate z) = stack (observed P.model) :=
      funext (word_sym v w tag U (fun i => symmetric_full _ (h i)) z)
    unfold transmitted givenCode
    rw [hi]
  exact hg.congr fun n => congrArg
    (fun f => Simple.average (simple tag v w n) f / n / d / log 2) (funext (hid n))
end Codes.MET

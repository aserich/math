import Tests
import Coding
open Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel
noncomputable section
namespace Codes.Coding
variable {Y : Type} [MeasurableSpace Y]
variable {d m k : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
    (W : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]

variable [NeZero d]
theorem graph_uniform :
    TendstoUniformly
      (fun r => codeEntropy (design v w (coarse W r)))
      (codeEntropy (design v w (exactChannel W))) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  have he' : 0 < ε/4 := by positivity
  have ht : ∀ᶠ r in atTop, ∀ i, GainClose (coarse W r i) (exactChannel W i) (ε/4) :=
    eventually_all.mpr fun i => gain_close (W i) he'
  filter_upwards [ht] with r hr
  intro n
  by_cases hn : n=0
  · simpa [codeEntropy,hn] using he
  let P := design v w (coarse W r)
  let R := design v w (exactChannel W)
  have hc : ∀ i, Chan (coarse W r i) 2 := fun i => ((finite_good v w W r).obs i).toChan
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hb : (1:ℝ) ≤ 2 := by norm_num
  have hL : GainClose P.model.localObs R.model.localObs (d*(ε/4)) := by
    have hh := GainClose.many (u:=fun _ => ε/4)
      (fun i => (hr i).pullback (fun z : Config Bool d => z i)) hb hb
      (fun i => (hc i).lift_map _) (fun i => (exact_chan W i).lift_map _)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using! hh
  have hp (i : Fin n) : Chan (observed P.model i) (2^d) :=
    (testRow_chan hb hc).lift_map (fun z : Words n d => z i)
  have hq (i : Fin n) : Chan (observed R.model i) (2^d) :=
    (testRow_chan hb (exact_chan W)).lift_map (fun z : Words n d => z i)
  have ho : GainClose (stack (observed (n:=n) P.model)) (stack (observed R.model))
      (n*(d*(ε/4))) := by
    have hh := GainClose.many (u:=fun _ => d*(ε/4))
      (fun i => hL.pullback (fun z : Words n d => z i)) (one_le_pow₀ hb) (one_le_pow₀ hb) hp hq
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using! hh
  rw [dist_comm,Real.dist_eq]
  change |(wireLaw n P.tag).E (givenWiring P) / n / d -
    (wireLaw n P.tag).E (fun e : Design n P.tag => givenWiring R e) / n / d| < _
  have hn' : 0 < (n:ℝ) := by positivity
  rw [← sub_div,← sub_div,← Selection.Dist.sub,abs_div,abs_div,abs_of_pos hd,abs_of_pos hn']
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [div_le_iff₀ hd,div_le_iff₀ hn']
  apply Selection.Dist.abs_bound
  intro e
  exact (Compare.entropy_close (stack_chan (one_le_pow₀ hb) hp) (stack_chan (one_le_pow₀ hb) hq)
    (lottery (code_nonempty P e)) ho).trans_eq (by ring)
end Codes.Coding

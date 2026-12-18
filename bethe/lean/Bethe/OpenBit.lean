module
public import Bethe.Kernel
public import Bethe.EdgeBounds

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

/-- Edge weight before the normalization by 1+w. -/
def edgeBit (c w : ℝ) (z : Obs) :=
  if z.2 then (if z.1.1 = z.1.2 then (if z.1.1 then w else w/c) else 0) else 1

def energyBit (c w : ℝ) (z : Obs) := if z.2 then log w - (1-up z.1.1)*log c else 0
def Compatible (w : ℝ) (d : Dist Obs) : Prop :=
  ∀ z, 0 < d z → z.2 = true → z.1.1 = z.1.2 ∧ 0 < w

variable {c w : ℝ} {d : Dist Obs}

theorem bit_sum (c w : ℝ) (i : Bool × Bool) : ∑ k, edgeBit c w (i,k) = W c w i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [edgeBit,W,add_comm]

theorem bit_nn (hc : 0 < c) (hw : 0 ≤ w) (z : Obs) : 0 ≤ edgeBit c w z := by
  unfold edgeBit;split_ifs <;> positivity

theorem bit_support (hc : 0 < c) (h : Compatible w d) (z : Obs) (hz : 0 < d z) :
    0 < edgeBit c w z ∧ log (edgeBit c w z) = energyBit c w z := by
  by_cases hb : z.2 = true
  · obtain ⟨ha,hw⟩ := h z hz hb
    by_cases hs : z.1.1 = true
    · simp [edgeBit,energyBit,hb,hs,← ha,up,hw]
    simp only [edgeBit,energyBit,ite_eq_left hb,ite_eq_left ha,ite_eq_right hs,up]
    simp [div_pos hw hc,log_div hw.ne' hc.ne']
  simp [edgeBit,energyBit,hb]

def pairLaw (d : Dist Obs) := d.image Prod.fst

def bitRef (hc : 0 < c) (hw : 0 ≤ w) (d : Dist Obs) : Dist Obs :=
  ⟨fun z => pairLaw d z.1 * (edgeBit c w z / W c w z.1),
    fun z => mul_nonneg ((pairLaw d).nn _) (div_nonneg (bit_nn hc hw z) (W_pos hc hw _).le),by
      rw [Fintype.sum_prod_type]
      have he (i : Bool × Bool) : (∑ k, pairLaw d i * (edgeBit c w (i,k) / W c w i)) =
          pairLaw d i := by
        rw [← Finset.mul_sum,← Finset.sum_div,bit_sum,div_self (W_pos hc hw _).ne',mul_one]
      exact (sum_congr rfl fun i _ => he i).trans (Dist.one _)⟩

theorem pair_pos (d : Dist Obs) (z : Obs) (h : 0 < d z) : 0 < pairLaw d z.1 := by
  simp only [pairLaw,Dist.image,Dist.E]
  exact sum_pos' (fun i _ => mul_nonneg (d.nn _) (by split <;> norm_num))
    ⟨z,mem_univ _,by simpa using h⟩

theorem bit_cross (hc : 0 < c) (hw : 0 ≤ w) (h : Compatible w d) :
    d.H + d.E (energyBit c w) ≤ (pairLaw d).E (fun i => log (W c w i)) + (pairLaw d).H := by
  have hh := d.support_cross (bitRef hc hw d) (fun z hz => mul_pos (pair_pos d z hz)
    (div_pos (bit_support hc h z hz).1 (W_pos hc hw _)))
  have he (z : Obs) (hz : 0 < d z) : -log (bitRef hc hw d z) =
      log (W c w z.1) + -log (pairLaw d z.1) - energyBit c w z := by
    change -log (pairLaw d z.1 * (edgeBit c w z / W c w z.1)) = _
    have ha := (bit_support hc h z hz)
    rw [log_mul (pair_pos d z hz).ne' (div_pos ha.1 (W_pos hc hw _)).ne',
      log_div ha.1.ne' (W_pos hc hw _).ne',ha.2];ring
  rw [d.support_eq he,Dist.sub,Dist.add] at hh
  rw [Dist.H_eq (pairLaw d),pairLaw,Dist.image_E,Dist.image_E]
  exact add_le_of_le_sub_right hh

theorem pair_marginals (d : Dist Obs) :
    Coupled (d.yes Obs.first) (d.yes Obs.second) (pairLaw d) := by
  constructor
  · intro f;rw [pairLaw,Dist.image_E];exact Dist.boolean d Obs.first f
  intro f;rw [pairLaw,Dist.image_E];exact Dist.boolean d Obs.second f

/-- The optimized open-bit inequality, valid on the complete support even at w=0. -/
theorem opening (hc : 0 < c) (hw : 0 ≤ w) (h : Compatible w d) :
    d.H - Bethe.h (d.yes Obs.first) - Bethe.h (d.yes Obs.second) +
      d.E (energyBit c w) - log (1+w) ≤ K c w (d.yes Obs.first) (d.yes Obs.second) := by
  have hh := bit_cross hc hw h
  have ht := edge_le hc hw (d.yes_unit _) (d.yes_unit _) (pair_marginals d)
  unfold edgeTerm at ht
  unfold K;linarith only [hh,ht]

end
end Bethe

module
public import Extremes.Ternary

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


structure BEC (μ : Trial Bool) (a : ℝ) : Prop where
  range : a ∈ Set.Icc (0:ℝ) 1
  eval : ∀ f : Dist Bool → ℝ, Continuous f →
    av μ f = (1-a) * f prior + a * ((f (atom true) + f (atom false))/2)

def reveal : Trial Bool := lawOf prior (draw prior atom)
def half : Trial Bool := lawOf prior (draw (prior.prod prior) fun z =>
  if z.1 then atom z.2 else prior)

theorem fully : BEC reveal 1 := by
  refine ⟨by constructor <;> norm_num,?_⟩
  intro f hf
  rw [reveal,mixture_eq _ _ _ hf,fair_avg]
  ring

theorem none : BEC (pureLaw prior) 0 :=
  ⟨⟨le_rfl,zero_le_one⟩,fun f _ => by simp⟩

theorem halfway : BEC half (1/2) := by
  refine ⟨by constructor <;> norm_num,?_⟩
  intro f hf
  rw [half,mixture_eq _ _ _ hf,Dist.prod_E]
  simp only [fair_avg,↓reduceIte,Bool.false_eq_true]
  ring

theorem BEC.mean (e : BEC μ a) : Bary prior μ := by
  intro c
  rw [e.eval _ (Dist.continuous_apply _),fair]
  cases c <;> norm_num [atom_apply] <;> ring

theorem BEC.support (e : BEC μ a) : Supports (av μ) {x | Ternary (mag x)} := by
  intro f hf h
  rw [e.eval f hf]
  have A := h prior (by exact Or.inl mag_prior)
  have B := h (atom true) (by exact Or.inr (by rw [mag_atom,spin_abs]))
  have C := h (atom false) (by exact Or.inr (by rw [mag_atom,spin_abs]))
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr e.range.2) A)
    (mul_nonneg e.range.1 (by positivity))

theorem BEC.strength (e : BEC μ a) : av μ (fun x => |mag x|) = a := by
  rw [e.eval _ mag_ct.abs]
  simp [mag_prior,mag_atom,spin_abs]

theorem fair_upper {f : Dist Bool → ℝ} (hf : CTest f) :
    f prior ≤ (f (atom true)+f (atom false))/2 := by
  have hh : Comb (1/2) (1/2) (atom true) (atom false) prior := by
    intro i
    rw [fair]
    cases i <;> norm_num [atom_apply]
  linarith [hf.mix (by norm_num) (by norm_num) (by norm_num) hh]


theorem envelope {f : Dist Bool → ℝ} (hf : CTest f) (p : Dist Bool) :
    f p ≤ f prior + (f (atom true) - f (atom false))/2 * mag p +
     ((f (atom true)+f (atom false))/2 - f prior) * |mag p| := by
  have he := sub_nonneg.mpr (mag_abs p)
  by_cases h : 0 ≤ mag p
  · rw [abs_of_nonneg h] at *
    have hh : Comb (1-mag p) (mag p) prior (atom true) p := by
      intro c
      rw [fair]
      cases c <;> norm_num [atom_apply,mag] <;> linarith [split_mass p]
    linarith [hf.mix he h (by ring) hh]
  · have hh := le_of_not_ge h
    rw [abs_of_nonpos hh] at *
    have hp : Comb (1- -mag p) (-mag p) prior (atom false) p := by
      intro c
      rw [fair]
      cases c <;> norm_num [atom_apply,mag] <;> linarith [split_mass p]
    linarith [hf.mix he (neg_nonneg.mpr hh) (by ring) hp]

theorem BEC.dominates (e : BEC μ a) (hn : Bary prior ν) (ha : av ν (fun p => |mag p|) ≤ a) :
    Below ν μ := by
  intro f hf
  let m := (f (atom true)+f (atom false))/2
  let j := (f (atom true)-f (atom false))/2
  have h1 : Continuous (fun p => f prior + j * mag p) :=
    continuous_const.add (continuous_const.mul mag_ct)
  have h2 : Continuous (fun p => (m-f prior) * |mag p|) := continuous_const.mul mag_ct.abs
  apply (av_mono ν hf.ct (h1.add h2) (envelope hf)).trans
  erw [av_add ν h1 h2,av_add ν continuous_const (continuous_const.mul mag_ct),
    (av_mean ν).const,av_left,av_left,mag_bary hn,e.eval f hf.ct]
  have hi : f prior ≤ m := fair_upper hf
  change _ ≤ (1-a) * f prior + a * m
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hi)]

theorem top (h : Bary prior μ) : Below μ reveal :=
  fully.dominates h ((av_mono μ mag_ct.abs continuous_const mag_abs).trans_eq ((av_mean μ).const _))
end
end Selection.Extremes

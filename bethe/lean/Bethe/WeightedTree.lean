module
public import Bethe.ExcessIncrement

@[expose] public section
namespace Bethe.Excess
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {T : Tree} {c w t a b p z : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

abbrev uniform (T : Tree) (hw : 0 ≤ w) : Tree :=
  { T with
    b := fun _ => 0
    w := fun _ _ => w
    mb := measurable_const
    mw := fun _ => measurable_const
    hb := fun _ => le_rfl
    hw := fun _ _ => hw
    same := fun _ _ _ => rfl }

def gap (T : Tree) (c w : ℝ) :=
  let U := uniform T (le_max_left 0 w)
  U.bethe c - U.B₀ c

def localGain (T : Tree) (c w : ℝ) (x : T.V → ℝ) (v : T.V) :=
  site c 0 (x v) - log (1+c) +
    (∑ i ∈ T.ports v, bond c w (x v) (x (T.move v i))) / 2

def payoff (T : Tree) (c w : ℝ) (x : T.V → ℝ) :=
  ∫ v, localGain T c w x v ∂T.μ

def intensity (T : Tree) := (∫ v, (T.degree v:ℝ) ∂T.μ) / 2

theorem intensity_nn (T : Tree) : 0 ≤ intensity T :=
  div_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _)) (by norm_num)

theorem bounded (T : Tree) (hw : 0 ≤ w) : (uniform T hw).Bounded w :=
  ⟨hw,fun _ => hw,fun _ _ => le_rfl⟩

theorem gap_eq (T : Tree) (c : ℝ) (hw : 0 ≤ w) :
    gap T c w = (uniform T hw).bethe c - (uniform T hw).B₀ c := by
  unfold gap
  simp only [max_eq_right hw]

theorem reference (T : Tree) (c : ℝ) (hw : 0 ≤ w) :
    (uniform T hw).B₀ c = log (1+c) + intensity T * baseBond c w := by
  have he (v : T.V) : (uniform T hw).star
      (fun a i => baseBond c ((uniform T hw).w a i)) v = (T.degree v:ℝ) * baseBond c w := by
    change (∑ _i ∈ T.ports v, baseBond c w) = _
    rw [sum_const,nsmul_eq_mul];rfl
  unfold B₀ intensity
  simp_rw [he]
  erw [integral_mul_const];ring

theorem local_eq (T : Tree) (c : ℝ) (hw : 0 ≤ w) (x : T.V → ℝ) (v : T.V) :
    localGain T c w x v = (uniform T hw).utility c x v -
      (log (1+c) + (T.degree v:ℝ) * (baseBond c w / 2)) := by
  unfold localGain bond
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  change _ = site c 0 (x v) + (∑ i ∈ T.ports v, K c w (x v) (x (T.move v i))) / 2 -
    (log (1+c) + ((T.ports v).card : ℝ) * (baseBond c w / 2))
  ring

theorem gain_int (hc : 0 < c) (hw : 0 ≤ w) (hf : T.FiniteMean) (hx : T.Trial c x) :
    Integrable (localGain T c w x) T.μ := by
  have hh : (uniform T hw).Trial c x := ⟨hx.meas,hx.ok⟩
  have hu : Integrable ((uniform T hw).utility c x) T.μ :=
    hh.utility_int hc (bounded T hw) hf
  simp_rw [show localGain T c w x = _ from funext (local_eq T c hw x)]
  exact hu.sub ((integrable_const _).add (hf.mul_const _))

theorem payoff_eq (hc : 0 < c) (hw : 0 ≤ w) (hf : T.FiniteMean) (hx : T.Trial c x) :
    payoff T c w x = (uniform T hw).value c x - (uniform T hw).B₀ c := by
  have hh : (uniform T hw).Trial c x := ⟨hx.meas,hx.ok⟩
  have hu : Integrable ((uniform T hw).utility c x) T.μ :=
    hh.utility_int hc (bounded T hw) hf
  unfold payoff
  simp_rw [local_eq T c hw]
  erw [integral_sub hu ((integrable_const (log (1+c))).add (hf.mul_const (baseBond c w / 2))),
    integral_add (integrable_const _) (hf.mul_const _),integral_mul_const,
    integral_const,probReal_univ,one_smul,reference]
  unfold value intensity
  change _ = (∫ v, (uniform T hw).utility c x v ∂T.μ) - _
  ring

theorem payoff_le (hc : 0 < c) (hw : 0 ≤ w) (hf : T.FiniteMean) (hx : T.Trial c x) :
    payoff T c w x ≤ gap T c w := by
  have hh : (uniform T hw).Trial c x := ⟨hx.meas,hx.ok⟩
  rw [gap_eq T c hw,payoff_eq hc hw hf hx,bethe_eq hc (bounded T hw),
    optimum_best hc (bounded T hw) hf]
  exact sub_le_sub (hh.le hc (bounded T hw) hf) le_rfl

theorem optimizer (hc : 0 < c) (hw : 0 ≤ w) (hf : T.FiniteMean) :
    ∃ (x : T.V → ℝ) (u : T.V → ℕ → ℝ), T.Trial c x ∧
      (uniform T hw).BP c x u ∧ gap T c w = payoff T c w x := by
  obtain ⟨x,hx⟩ := greatest_exists hc (bounded T hw)
  have he : T.Trial c x := ⟨hx.1.1.meas,hx.1.1.ok⟩
  refine ⟨x,_,he,hx.bp hc (bounded T hw),?_⟩
  rw [gap_eq T c hw,payoff_eq hc hw hf he,bethe_eq hc (bounded T hw),
    hx.1.value hc (bounded T hw) hf]

theorem nonnegative (hc : 0 < c) (hw : 0 ≤ w) (hf : T.FiniteMean) : 0 ≤ gap T c w := by
  have hx : T.Trial c (fun _ => floorProb c) := ⟨measurable_const,fun _ => floor_allowed hc⟩
  have he := payoff_le hc hw hf hx
  rwa [payoff_eq hc hw hf hx,floor_value hc (bounded T hw) hf (fun _ => rfl),sub_self] at he

end
end Bethe.Excess

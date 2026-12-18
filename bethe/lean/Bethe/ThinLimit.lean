module
public import Bethe.ThinWindow

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n m r i j R s d k : ℕ} {v : T.V}
    {a b c W t δ ε p q : ℝ} (L : T.Timing)

namespace Omit

def none (T : Tree) (N : ℕ) : T.Omit N :=
  ⟨fun _ _ => False,fun _ => MeasurableSet.empty,fun _ _ _ => Iff.rfl,fun _ _ _ => False.elim⟩

theorem none_value {x : T.V → ℝ} (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hx : T.Trial c x) (N : ℕ) :
    ((Omit.none T N).net c W).value c x = T.value c x := by
  erw [value_eq _ hc hW hf hx]
  have h : (Omit.none T N).link c W x = T.edge c x :=
    funext fun _ => funext fun _ => ite_eq_right (fun he => he)
  simp only [localScore,h,value,utility]

theorem win_dominates (A : T.Omit N) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.selector c ≤ᵐ[T.μ] A.win c W := by
  let B := Omit.none T N
  have ht := (selector_greatest hc hW).1
  have h : (B.net c W).Wins c (T.selector c) := by
    refine ⟨B.trial ht.1 _,((B.trial ht.1 _).achieves_iff hc (B.bounded hW c)
      (B.finite hf _ _)).mpr ?_⟩
    rw [optimum_best hc (B.bounded hW c) (B.finite hf _ _)]
    refine best_le hc fun y hy => ?_
    have h₁ := none_value hc hW hf (B.original hy) N
    exact h₁.trans_le (((B.original hy).le hc hW hf).trans_eq
      ((ht.best hc hW hf).symm.trans (none_value hc hW hf ht.1 N).symm))
  exact greater (A:=B) (fun _ _ _ => False.elim) hc hW hf h (A.win_max hc hW)

end Omit
namespace Timing

theorem late (hr : L.Regular) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) (N : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, ∀ᶠ n in atTop, ¬(L.stage N (p n)).drop v i := by
  filter_upwards [hr.1] with v hv i hi
  filter_upwards [hp.eventually_lt_const (hv i hi)] with n hn
  exact fun h => hn.not_gt h.2

theorem value_limit (hr : L.Regular) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) (N : ℕ) {X : ℕ → T.V → ℝ} {x : T.V → ℝ}
    (hX : ∀ n, T.Trial c (X n)) (hx : T.Trial c x)
    (ht : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v))) :
    Tendsto (fun n => ((L.stage N (p n)).net c W).value c (X n)) atTop (𝓝 (T.value c x)) := by
  let A (n) := L.stage N (p n)
  have he (n) := (A n).value_eq hc hW hf (hX n)
  simp_rw [show ∀ n, ((L.stage N (p n)).net c W).value c (X n) = _ from he]
  refine tendsto_integral_of_dominated_convergence (F:=fun n => (A n).localScore c W (X n))
    (fun v => log 2 + W + |log c| + T.degree v*(W+2*toll c W)/2)
    (fun n => ((A n).score_int hc hW hf (hX n)).aestronglyMeasurable)
    ((integrable_const _).add (((show Integrable (fun v => (T.degree v:ℝ)) T.μ from hf).mul_const _).div_const _))
    (fun n => Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le
      ((A n).score_abs hc hW (hX n) v)) ?_
  filter_upwards [ht,T.ae_move ht,L.late hr hp N] with v hv hu hz
  have h1 : Continuous (fun z => site c (T.b v) z) := by unfold site h;fun_prop
  refine ((h1.tendsto _).comp hv).add (Tendsto.div_const (tendsto_finsetSum _ ?_) _)
  intro i hi
  have he := tendsto_K hc (T.hw v i) (hx.unit hc _) (hx.unit hc _)
    tendsto_const_nhds hv (hu i hi)
    (Eventually.of_forall fun n => ⟨T.hw v i,(hX n).unit hc v,(hX n).unit hc _⟩)
  exact he.congr' ((hz i hi).mono fun _ h => (ite_eq_right h).symm)

end Timing
end
end Bethe.Tree

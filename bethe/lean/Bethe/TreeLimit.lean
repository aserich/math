module
public import Bethe.RuleValue

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


/-- Decreasing degree cutoffs. A trial of value minus infinity
dominates no real level in the definition of Achieves. -/
def optimum (T : Tree) (c : ℝ) := ⨅ d : ℕ, (T.cut d).best c

def Wins (T : Tree) (c : ℝ) (x : T.V → ℝ) :=
  T.Trial c x ∧ T.Achieves c x (T.optimum c)

def Greatest (T : Tree) (c : ℝ) (x : T.V → ℝ) :=
  T.Wins c x ∧ ∀ y, T.Wins c y → y ≤ᵐ[T.μ] x

theorem Trial.cut_le (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (h : k ≤ d) :
    (T.cut d).value c x ≤ (T.cut k).value c x := by
  refine integral_mono (μ:=T.μ)
    ((hx.cut d).utility_int hc (T.cut_bounded hW _) (T.cut_cap _).finite)
    ((hx.cut k).utility_int hc (T.cut_bounded hW _) (T.cut_cap _).finite) fun v => ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonpos (f:=T.edge c x v) (T.cut_mono h v)
      (fun i _ _ => hx.edge_le hc _ _)) (by norm_num : (0:ℝ) ≤ 2))

theorem Trial.cut_eq (_hx : T.Trial c x) (hd : T.Cap d) :
    (T.cut d).value c x = T.value c x := by
  refine integral_congr_ae (μ:=T.μ) (Eventually.of_forall fun v => ?_)
  change T.vertex c x v + (∑ i ∈ (T.cut d).ports v, T.edge c x v i)/2 =
    T.vertex c x v + (∑ i ∈ T.ports v, T.edge c x v i)/2
  rw [T.cut_full hd]

theorem Trial.cut_value (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    Tendsto (fun d => (T.cut d).value c x) atTop (𝓝 (T.value c x)) := by
  have hi := hx.vertex_int hc hW
  have he := hx.edge_int hc hW hf
  let A (v : T.V) := |T.vertex c x v| + |T.star (T.edge c x) v / 2|
  have ha : Integrable A T.μ := hi.abs.add (he.div_const 2).abs
  refine tendsto_integral_of_dominated_convergence (μ:=T.μ) (F:=fun d => (T.cut d).utility c x) A
    (fun d => ((hx.cut d).utility_m hc).aestronglyMeasurable) ha ?_ ?_
  · intro d
    refine Eventually.of_forall fun v => ?_
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    have h1 : T.star (T.edge c x) v ≤ (T.cut d).star ((T.cut d).edge c x) v :=
      sum_le_sum_of_subset_of_nonpos (f:=T.edge c x v) (T.cut_sub _ _)
        fun i _ _ => hx.edge_le hc _ _
    have h2 : (T.cut d).star ((T.cut d).edge c x) v ≤ 0 :=
      sum_nonpos fun _ _ => (hx.cut d).edge_le hc _ _
    rw [abs_div,abs_div,abs_of_nonpos h2,abs_of_nonpos (h1.trans h2)]
    exact div_le_div_of_nonneg_right (neg_le_neg h1) (abs_nonneg _)
  refine Eventually.of_forall fun v => tendsto_const_nhds.congr' ?_
  filter_upwards [T.cut_eventual v] with d hd
  change T.utility c x v = T.vertex c x v + (∑ i ∈ (T.cut d).ports v, T.edge c x v i)/2
  rw [hd];rfl

theorem Trial.achieves_iff (hx : T.Trial c x) (hc : 0 < c) (hW : T.Bounded W)
    (hf : T.FiniteMean) : T.Achieves c x s ↔ s ≤ T.value c x :=
  ⟨fun h => ge_of_tendsto (hx.cut_value hc hW hf) (Eventually.of_forall h),
   fun h d => h.trans (le_of_tendsto (hx.cut_value hc hW hf)
      ((eventually_ge_atTop d).mono fun _ e => hx.cut_le hc hW e))⟩

theorem cut_best_anti (hc : 0 < c) (hW : T.Bounded W) :
    Antitone (fun d => (T.cut d).best c) := by
  intro i j h
  refine best_le hc fun z hz => ?_
  have ht : T.Trial c z := ⟨hz.meas,hz.ok⟩
  exact (ht.cut_le hc hW h).trans ((ht.cut i).le hc (T.cut_bounded hW i) (T.cut_cap i).finite)

theorem optimum_floor (hc : 0 < c) (hW : T.Bounded W) (d : ℕ) :
    0 ≤ (T.cut d).best c := zero_le_best hc (T.cut_bounded hW d) (T.cut_cap d).finite

theorem cut_best_bdd (hc : 0 < c) (hW : T.Bounded W) :
    BddBelow (Set.range fun d => (T.cut d).best c) :=
  ⟨0,by rintro _ ⟨d,rfl⟩;exact optimum_floor hc hW d⟩

theorem optimum_limit (hc : 0 < c) (hW : T.Bounded W) :
    Tendsto (fun d => (T.cut d).best c) atTop (𝓝 (T.optimum c)) :=
  tendsto_atTop_ciInf (cut_best_anti hc hW) (cut_best_bdd hc hW)

theorem optimum_le (hc : 0 < c) (hW : T.Bounded W) (d : ℕ) :
    T.optimum c ≤ (T.cut d).best c := ciInf_le (cut_best_bdd hc hW) d

theorem optimum_nn (hc : 0 < c) (hW : T.Bounded W) : 0 ≤ T.optimum c :=
  le_ciInf (optimum_floor hc hW)

theorem Achieves.le (h : T.Achieves c x s) (hx : T.Trial c x) (hc : 0 < c)
    (hW : T.Bounded W) : s ≤ T.optimum c :=
  le_ciInf fun d => (h d).trans ((hx.cut d).le hc (T.cut_bounded hW d) (T.cut_cap d).finite)

theorem Same.optimum {S : Tree} (h : T.Same S) (hc : 0 < c) (hW : T.Bounded W) (hs : S.Bounded W) :
    T.optimum c = S.optimum c := congrArg iInf (funext (h.best_cut hc hW hs))

theorem Wins.value (h : T.Wins c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.value c x = T.optimum c :=
  ((h.1.achieves_iff hc hW hf).mpr le_rfl |>.le h.1 hc hW).antisymm ((h.1.achieves_iff hc hW hf).mp h.2)

theorem Greatest.unique (hx : T.Greatest c x) (hy : T.Greatest c y) :
    x =ᵐ[T.μ] y :=
  (hy.2 x hx.1).antisymm (hx.2 y hy.1)

end
end Bethe.Tree

module
public import Bethe.Atoms

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

variable {P : Paint} {T : Tree} {U : ℕ → Tree} {r : ℕ} {f : ℕ → ℝ} {a : ℝ}

theorem atom_sum (T : Tree) (P : Paint) (r : ℕ) {b : ℝ} (hf : ∀ i, |f i| ≤ b) :
    HasSum (fun i => atom T P r i * f i) (T.test P r f) := by
  let F (i : ℕ) := {v | T.code P r v = i}
  have hm (i) : MeasurableSet (F i) := measurableSet_eq_fun (T.mcode P r) measurable_const
  have hd : Pairwise (fun i j => Disjoint (F i) (F j)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)
  have he : (⋃ i, F i) = Set.univ := Set.eq_univ_of_forall (fun v =>
    Set.mem_iUnion.mpr ⟨_,rfl⟩)
  have hi := int_bound (μ:=T.μ) (meas_discrete f (T.mcode P r)) (fun v => hf _)
  have hs := hasSum_integral_iUnion hm hd (hi.integrableOn)
  rw [he,setIntegral_univ] at hs
  refine hs.congr_fun fun i => ?_
  rw [setIntegral_congr_fun (g:=fun _ => f i) (hm i) (fun v hv => congrArg f hv),
    setIntegral_const,smul_eq_mul]
  rfl

theorem atom_lower (he : ∀ i, Tendsto (fun n => atom (U n) P r i) atTop (𝓝 (atom T P r i)))
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 2) (ha : a < T.test P r f) :
    ∀ᶠ n in atTop, a < (U n).test P r f := by
  have hb (i) := (abs_of_nonneg (hf i).1).trans_le (hf i).2
  have ht : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, atom T P r i * f i) atTop
      (𝓝 (T.test P r f)) := atom_sum T P r hb
  obtain ⟨s,hs⟩ := (ht.eventually_const_lt ha).exists
  have hv := tendsto_finsetSum s fun i _ => (he i).mul_const (f i)
  filter_upwards [hv.eventually_const_lt hs] with n hn
  have hh := atom_sum (U n) P r hb
  exact hn.trans_le ((hh.summable.sum_le_tsum s
    (fun i _ => mul_nonneg (atom_unit ..).1 (hf i).1)).trans_eq hh.tsum_eq)

theorem observes (he : ∀ r i, Tendsto (fun n => atom (U n) P r i) atTop (𝓝 (atom T P r i))) :
    T.Observes U P := by
  intro r f hf
  have hi (S : Tree) := int_bound (μ:=S.μ) (meas_discrete f (S.mcode P r)) (fun v => hf _)
  have plus (S : Tree) : S.test P r (fun i => 1+f i) = 1+S.test P r f := by
    rw [Tree.test,integral_add (integrable_const _) (hi S),integral_const,probReal_univ,one_smul];rfl
  have minus (S : Tree) : S.test P r (fun i => 1-f i) = 1-S.test P r f := by
    rw [Tree.test,integral_sub (integrable_const _) (hi S),integral_const,probReal_univ,one_smul];rfl
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have hb' : 1+b < T.test P r (fun i => 1+f i) := by rw [plus];linarith
    filter_upwards [atom_lower (he r) (fun i => by
      have hh := abs_le.mp (hf i);constructor <;> linarith) hb'] with n hn
    rw [plus] at hn
    linarith
  have hb' : 1-b < T.test P r (fun i => 1-f i) := by rw [minus];linarith
  filter_upwards [atom_lower (he r) (fun i => by
    have hh := abs_le.mp (hf i);constructor <;> linarith) hb'] with n hn
  rw [minus] at hn
  linarith

end
end Bethe.CM

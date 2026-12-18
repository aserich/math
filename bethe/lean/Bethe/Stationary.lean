module
public import Bethe.Update

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


theorem ae_eq_of_order {A : Type} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (he : f ≤ᵐ[μ] g) (h : (∫ v, g v ∂μ) ≤ ∫ v, f v ∂μ) : f =ᵐ[μ] g := by
  have hn : 0 ≤ᵐ[μ] fun v => g v - f v := he.mono fun _ hi => sub_nonneg.mpr hi
  have hz : (∫ v, g v - f v ∂μ) = 0 :=
    le_antisymm (by rw [integral_sub hg hf];exact sub_nonpos.mpr h) (integral_nonneg_of_ae hn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp hz] with v hv
  exact (sub_eq_zero.mp hv).symm

theorem Wins.deviate_ae (h : T.Wins c x) (hy : T.Trial c y) (hc : 0 < c) (hW : T.Bounded W)
    (hf : T.FiniteMean) :
    ∀ᵐ v ∂T.μ, T.single c x v (y v) ≤ T.single c x v (x v) := by
  let p (v : T.V) := T.single c x v (x v) < T.single c x v (y v)
  let z (v : T.V) := if p v then y v else x v
  have hm : MeasurableSet {v | p v} := measurableSet_lt (h.1.single_m h.1 hc) (h.1.single_m hy hc)
  have hz : T.Trial c z := by
    refine ⟨Measurable.ite hm hy.meas h.1.meas,fun v => ?_⟩
    unfold z;split
    · exact hy.ok _
    exact h.1.ok _
  have hg (v : T.V) : T.single c x v (x v) ≤ T.single c x v (z v) := by
    by_cases hp : p v
    · rw [show z v = _ from ite_eq_left hp];exact le_of_lt hp
    rw [show z v = _ from ite_eq_right hp]
  filter_upwards [ae_eq_of_order (h.1.single_int h.1 hc hW hf)
    (h.1.single_int hz hc hW hf) (Eventually.of_forall hg) (h.deviate hz hc hW hf)] with v hv
  by_contra! hp
  rw [show z v = y v from ite_eq_left (show p v from hp)] at hv
  exact hp.ne hv

theorem Trial.single_cont (hx : T.Trial c x) (hc : 0 < c) (v : T.V) :
    Continuous (fun z : Set.Icc (floorProb c) 1 => T.single c x v z.val) := by
  have hs : Continuous (fun z : Set.Icc (floorProb c) 1 => site c (T.b v) z.val) := by
    unfold site h;fun_prop
  refine hs.add (continuous_finsetSum _ (fun i _ => ?_))
  exact (cont_K hc).comp (show Continuous (fun z : Set.Icc (floorProb c) 1 =>
    (⟨(T.w v i,z.val,x (T.move v i)),T.hw v i,Allowed.unit z.property hc,hx.unit hc _⟩ : weights)) by
    fun_prop)

theorem Wins.single (h : T.Wins c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    ∀ᵐ v ∂T.μ, ∀ z, Allowed c z → T.single c x v z ≤ T.single c x v (x v) := by
  let I := Set.Icc (floorProb c) 1
  have : Nonempty I := ⟨⟨1,one_allowed hc⟩⟩
  obtain ⟨f,hf'⟩ := TopologicalSpace.exists_dense_seq I
  have ht (i : ℕ) : T.Trial c (fun _ => (f i).val) := ⟨measurable_const,fun _ => (f i).property⟩
  filter_upwards [ae_all_iff.mpr (fun i => h.deviate_ae (ht i) hc hW hf)] with v hv z hz
  exact hf'.induction_on (p:=fun t => T.single c x v t.val ≤ T.single c x v (x v))
    ⟨z,hz⟩ (isClosed_le (h.1.single_cont hc v) continuous_const) hv

theorem Trial.local_cont (hx : T.Trial c x) (hc : 0 < c) (v : T.V) :
    ContinuousWithinAt (T.localTotal c x v) (Set.Icc (floorProb c) 1) (x v) := by
  have hl : Tendsto id (𝓝[Set.Icc (floorProb c) 1] (x v)) (𝓝 (x v)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine Tendsto.const_add _ (tendsto_finsetSum _ (fun i _ => ?_))
  refine tendsto_incoming hc (T.hw v i) (hx.unit hc _) (hx.unit hc _)
    tendsto_const_nhds hl tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ⟨T.hw _ _,Allowed.unit hz hc,hx.unit hc _⟩

def Stationary (T : Tree) (c : ℝ) (x : T.V → ℝ) :=
  ∀ᵐ v ∂T.μ, x v = spin c (T.localTotal c x v (x v))

theorem Wins.stationary (h : T.Wins c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.Stationary c x := by
  filter_upwards [h.single hc hW hf] with v hv
  apply equilibrium hc (h.1.ok v) _ (h.1.local_cont hc v)
  · intro he
    rw [he]
    exact add_nonneg (T.hb _) (sum_nonneg fun _ _ => floor_incoming hc (T.hw _ _) (h.1.ok _))
  intro z hz h1
  have h2 := sum_le_sum (s:=T.ports v) fun i _ =>
    edge_support hc (T.hw v i) (hz.unit hc) (h.1.unit hc (T.move v i)) (h.1.unit hc v)
  rw [sum_add_distrib,← Finset.mul_sum] at h2
  have h3 := site_support hc (T.b v) (h.1.unit hc v) (hz.pos hc) h1
  specialize hv z hz
  unfold Tree.single at hv
  unfold localTotal
  linarith only [h2,h3,hv]

end
end Bethe.Tree

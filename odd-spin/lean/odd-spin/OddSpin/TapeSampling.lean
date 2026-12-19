module
public import OddSpin.TapeMass

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Exchangeability and consistency under finite conditioning
The entire coarse tree can be exposed before sampling any of
the labels. Its subarrays have exactly the conditional law that
one would obtain by exposing just the requested paths. -/
open Set
variable {n l : ℕ} {ms : List ℝ} {T U : Shape} {σ : ℕ → ℕ} {f : Shape → ℝ} {C : ℝ}

lemma observe_trim (hn : 0<n) (ht : Good (n+1) T) (ms : List ℝ)
    (hf : Measurable f) (hb : ∀ V, |f V| ≤ C) :
    retainedAvg (n+1) ms (fun V => f (pick n id V)) T = retainedAvg n ms f (pick n id T) := by
  rw [retainedAvg,retainedAvg,portion_step hn ms T hf hb,chance_step hn,
    mul_div_mul_left _ _ (jumpMass_pos ht hn ms).ne']

lemma observe_prefix (hn : 0<n) (hl : n≤l) (ht : Good l T) (ms : List ℝ)
    (hf : Measurable f) (hb : ∀ V, |f V| ≤ C) :
    retainedAvg l ms (fun V => f (pick n id V)) T = retainedAvg n ms f (pick n id T) := by
  induction hl generalizing T with
  | refl =>
    rw [ht.toValid.pick_id]
    unfold retainedAvg
    congr 1
    apply integral_congr_ae
    filter_upwards [portion_ae n ms T] with U hu using congrArg f hu.1.toValid.pick_id
  | @step l h ih =>
    have he := observe_trim (hn.trans_le h) ht ms (f:=fun V => f (pick n id V))
      (hf.comp (pick_meas _ _)) (fun _ => hb _)
    rw [ih (ht.trim l.le_succ)] at he
    simpa only [pick_comp (l:=l) (σ:=id) (γ:=id) (n:=n) (fun _ hi => hi.trans_le h),
      Function.id_comp] using he

lemma portion_permute (h : Correct l l σ) (hv : ∀ i < l, σ i < l) (hs : SurjOn σ (Iio l) (Iio l))
    (ms : List ℝ) (T : Shape) (hf : Measurable f) :
    (∫ U, f (pick l σ U) ∂portion l ms T) =
      ∫ U, f U ∂portion l ms (pick l σ T) := by
  rw [portion_integral,portion_integral]
  have hp := hf.mul (reading_reads l ms (pick l σ T)).meas
  have he := integral_map (pick_meas l σ).aemeasurable (hp.aestronglyMeasurable
    (μ:=(Tree.law l).map (pick l σ)))
  simp only [h.map_eq, Pi.mul_apply] at he
  rw [he]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  refine congrArg (f (pick l σ U) * ·) (congrArg yes (propext ?_))
  constructor
  · intro hu m hm i hi j hj
    rw [pick_at hi hj,pick_at hi hj]
    exact hu _ hm _ (hv _ hi) _ (hv _ hj)
  intro hu m hm i hi j hj
  obtain ⟨k,hk,rfl⟩ := hs hi
  obtain ⟨z,hz,rfl⟩ := hs hj
  have hh := hu _ hm k hk z hz
  change k<l at hk
  change z<l at hz
  rwa [pick_at hk hz,pick_at hk hz] at hh

theorem observe_sample (hn : 0<n) (ht : Good l T)
    (hv : ∀ i < n, σ i < l) (hi : InjOn σ (Iio n)) (ms : List ℝ)
    (hf : Measurable f) (hb : ∀ V, |f V| ≤ C) :
    retainedAvg l ms (fun V => f (pick n σ V)) T =
      retainedAvg n ms f (pick n σ T) := by
  have hl : n≤l := by
    have hh := Finset.card_le_card_of_injOn σ (s:=Finset.range n) (t:=Finset.range l)
      (fun i h => Finset.mem_range.mpr (hv i (Finset.mem_range.mp h)))
      (hi.mono fun i h => Finset.mem_range.mp h)
    simpa using hh
  obtain ⟨τ,hτ,hc,he⟩ := complete hl hv hi
  have hs : SurjOn τ (Iio l) (Iio l) := fun i hu =>
    ⟨τ.symm i,hτ.inv.fn _ hu,τ.apply_symm_apply i⟩
  have hm : chance l ms T = chance l ms (pick l τ T) :=
    portion_permute hc hτ.fn hs ms T (f:=fun _ => 1) measurable_const
  have hp : retainedAvg l ms (fun V => f (pick n σ V)) T =
      retainedAvg l ms (fun V => f (pick n id V)) (pick l τ T) := by
    have h₁ := portion_permute (f:=fun V => f (pick n id V)) hc hτ.fn hs ms T (hf.comp (pick_meas _ _))
    simp_rw [pick_comp (σ:=id) (γ:=τ) (n:=n) (l:=l) (fun _ hi => hi.trans_le hl),
      pick_congr (σ:=τ ∘ id) (γ:=σ) he] at h₁
    rw [retainedAvg,retainedAvg,h₁,hm]
  rw [hp,observe_prefix hn hl (ht.subtree hτ.fn τ.injective.injOn) ms hf hb,
    pick_comp (σ:=id) (γ:=τ) (n:=n) (l:=l) (fun _ hi => hi.trans_le hl),
    pick_congr (σ:=τ ∘ id) (γ:=σ) he]


end
end OddSpin.Layer

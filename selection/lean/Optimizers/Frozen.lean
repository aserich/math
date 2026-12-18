module
public import Optimizers.Simultaneous

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

/-- Freezing on both ends avoids differentiating any fixed law. -/
theorem freeze (l : Valid L b) (hw : ∀ i, W i ∈ Set.Icc (0:ℝ) b)
    (ht : 0 ≤ T) (ho : Optimum p W T 0 opt)
    (hs : Optimum p W T L r) (hf : response p W T L μ = μ) (hr : value p W T L μ = r) :
    opt ≤ r ∧ r ≤ opt + av μ (gain L) := by
  constructor
  · obtain ⟨ν,hf',he,_⟩ := ho
    have le := forward_trial (Valid.zero l.ge) l hw ht hf'
    rw [zero_add,he] at le
    have hh := hs.comparable l hw ht (Or.inl le.1)
    have hn := av_support ν l.gain_ct fun q _ => l.gain_nn q
    linarith [le.2]
  · have m := messages_valid l.ge hw ht μ
    have ho' := m.below_add l p
    have hu := (m.cost_add_bounds l p).2
    unfold response at hf
    rw [add_comm _ L,hf] at ho' hu
    have hfix : Below (response p W T 0 μ) μ := by rwa [response,zero_add]
    have hle := ho.comparable (Valid.zero l.ge) hw ht (Or.inr hfix)
    rw [value,zero_add] at hle
    rw [value] at hr
    linarith

variable {ι : Type} {S : Finset ι} {w : ι → Q → ℝ} {x : ι → Trial Q}

theorem one_combination (S : Finset ι) (w : ι → Q → ℝ) (s : ℝ) (μ : Trial Q) :
    av μ (gain (s • ∑ i ∈ S, point (w i))) = s * ∑ i ∈ S, probe μ (w i) := by
  have he : gain (s • ∑ i ∈ S, point (w i)) =
      fun p => s * ∑ i ∈ S, ridge (w i) p := by
    funext p
    simp only [gain,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,point]
  rw [he,av_left,av_sum S (f:=fun p i => ridge (w i) p) (fun _ _ => ridge_p _)]
  rfl

theorem finite_comparison (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (ho : Optimum p W T 0 opt) (hs : 0 < s) (hw : ∀ i ∈ S, w i ∈ box Q a b)
    (hx : ∀ i ∈ S, Best p W T opt (x i))
    (hu : Optimum p W T (s • ∑ i ∈ S, point (w i)) r) :
    opt + s * (∑ i ∈ S, probe (x i) (w i)) ≤ r := by
  have hu' := (ok_sum H.pos.le H.one hw).scale hs.le
  by_contra! h
  let d := (opt + s * (∑ i ∈ S, probe (x i) (w i)) - r)/2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨n,h1,h2⟩ := ((gain_sum H hk ht ho hs.le hw hx d hd).and
    (finite_upper hu' H hk ht hu hd)).exists
  unfold d at h1 h2
  linarith

end
end Selection.Optimizers

module
public import Selection.Gap

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q : Dist S} {L K : Rate S} {a b : ℝ}
  {u v : S → ℝ} {f g : Dist S → ℝ}

omit [Fintype S] in
theorem Finer.mix_up (h : Finer L K) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Finer L (blend L K x) := by
  intro F hF
  change L F ≤ (1-x) * L F + x * K F
  nlinarith [mul_le_mul_of_nonneg_left (h F hF) hx.1]

omit [Fintype S] in
theorem Finer.mix_down (h : Finer K L) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Finer (blend L K x) L := by
  intro F hF
  change (1-x)*L F + x*K F ≤ L F
  nlinarith [mul_le_mul_of_nonneg_left (h F hF) hx.1]

theorem Finer.av_gain {μ ν : Trial S} (h : Finer L K) (l : Regular L) (k : Regular K)
    (hu : Below μ ν) : av μ (gain K) - av μ (gain L) ≤ av ν (gain K) - av ν (gain L) := by
  rw [← av_sub μ k.gain_ct l.gain_ct,← av_sub ν k.gain_ct l.gain_ct]
  exact hu _ (h.diff_convex l k)

theorem Valid.cost_tangent (r : Valid L b) (k : Valid K b)
    (p : Dist S) (h : Finer L K ∨ Finer K L) :
    av (update p L) (gain K) - av (update p L) (gain L) ≤ cost p K - cost p L := by
  refine r.cost_compare k p fun x hx => ?_
  rcases h with h|h
  · exact h.av_gain r.toRegular k.toRegular ((h.mix_up hx).update_le r (r.mix k hx) p)
  have hc := h.av_gain k.toRegular r.toRegular ((h.mix_down hx).update_le (r.mix k hx) r p)
  linarith

theorem Valid.gain_convex (r : Valid L b) : CTest (gain L) := by
  refine ⟨r.gain_ct,?_⟩
  intro p q z a c ha hc he hm
  have hh : 0 ≤ L (fun v => a * ridge v p + c * ridge v q - ridge v z) :=
    r.supp (cone_gap ha hc he hm).ct fun v hv =>
      sub_nonneg.mpr ((c_ridge (box_nn hv)).mix ha hc he hm)
  rwa [r.gap_gain,sub_nonneg] at hh

theorem Valid.gain_nn (r : Valid L b) (p : Dist S) : 0 ≤ gain L p :=
  r.supp (ridge_v p) fun _ hv => phi_nn (p.nonneg (box_nn hv))

theorem Valid.gain_bound (r : Valid L b) (p : Dist S) {C : ℝ}
    (h : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) : gain L p ≤ C * mass L := by
  rw [← r.const]
  exact Supports.le r.supp r.toRules (ridge_v p) continuous_const
    (fun v hv => h _ (p.bounds hv))

theorem Valid.cost_bounds (r : Valid L b) (p : Dist S) :
    gain L p ≤ cost p L ∧ cost p L ≤ av (update p L) (gain L) := by
  have z : Valid (0 : Rate S) b := Valid.zero r.ge
  have hn : gain (0 : Rate S) = fun _ => 0 := rfl
  constructor
  · have hh := z.cost_compare r p (c := gain L p) (by
      intro x hx
      rw [hn,av_const,sub_zero]
      exact bary_jensen ((z.mix r hx).update_bary p) r.gain_convex)
    rwa [cost_zero,sub_zero] at hh
  have hh := r.cost_compare z p (c := -av (update p L) (gain L)) (by
    intro x hx
    rw [hn,av_const,zero_sub,neg_le_neg_iff]
    have he : blend L 0 x + x • L = L := by
      rw [blend,smul_zero,add_zero,← add_smul,sub_add_cancel,one_smul]
    have ht := (r.mix z hx).below_add (r.scale hx.1) p
    rw [he] at ht
    exact ht _ r.gain_convex)
  rw [cost_zero,zero_sub,neg_le_neg_iff] at hh
  exact hh

theorem Valid.cost_nn (r : Valid L b) (p : Dist S) : 0 ≤ cost p L :=
  (r.gain_nn p).trans (r.cost_bounds p).1

theorem Valid.cost_bound (r : Valid L b) (p : Dist S) {C : ℝ}
    (h : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) : cost p L ≤ C * mass L := by
  exact (r.cost_bounds p).2.trans ((av_mono (update p L) r.gain_ct continuous_const
    fun q => r.gain_bound q h).trans_eq (av_const _ _))

theorem Valid.cost_add_bounds (r : Valid L b) (k : Valid K a) (p : Dist S) :
    av (update p L) (gain K) ≤ cost p (L+K) - cost p L ∧
    cost p (L+K) - cost p L ≤ av (update p (L+K)) (gain K) := by
  rw [r.cost_rate k p,add_sub_cancel_left,r.tower k p k.gain_ct]
  exact ⟨av_mono _ k.gain_ct k.cost_ct (fun q => (k.cost_bounds q).1),
    av_mono _ k.cost_ct ((av_ct k.gain_ct).comp k.update_ct) (fun q => (k.cost_bounds q).2)⟩

theorem Valid.cost_add_le (r : Valid L b) (k : Valid K a) (p : Dist S) {C : ℝ}
    (h : ∀ x ∈ Set.Icc 0 a, phi x ≤ C) : cost p (L+K) ≤ cost p L + C * mass K := by
  rw [r.cost_rate k p]
  exact add_le_add_right ((av_mono _ k.cost_ct continuous_const (fun q =>
    k.cost_bound q h)).trans_eq (av_const _ _)) _

theorem Valid.cost_mono (r : Valid L b) (k : Valid K a) (p : Dist S) :
    cost p L ≤ cost p (L+K) := by
  rw [r.cost_rate k p]
  exact le_add_of_nonneg_right ((av_const _ 0).symm.trans_le
    (av_mono _ continuous_const k.cost_ct k.cost_nn))

theorem Valid.cost_dist (r : Valid L b) (k : Valid K b) (p : Dist S) {C : ℝ}
    (h : ∀ q, |gain K q - gain L q| ≤ C) : |cost p K - cost p L| ≤ C := by
  have h' (μ : Trial S) : |av μ (gain K) - av μ (gain L)| ≤ C :=
    av_dist μ k.gain_ct r.gain_ct h
  apply abs_le.mpr
  refine ⟨r.cost_compare k p (fun _ _ => (abs_le.mp (h' _)).1),?_⟩
  have hc := k.cost_compare r p (c := -C) fun x _ => by
    linarith [(abs_le.mp (h' (update p (blend K L x)))).2]
  linarith

end
end Selection


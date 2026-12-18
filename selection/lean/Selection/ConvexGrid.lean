module
public import Selection.BetheDerivative

/-! Interpolation with a common finite grid of pinning exposures. -/
@[expose] public section
open Real Finset Filter Topology
noncomputable section
namespace Selection
variable {Q : Type} [Fintype Q] {n k N : ℕ} {a b h T : ℝ} {μ : Trial Q} {p : Dist Q}
  {W : Config Q k → ℝ} {X K : Rate Q} {A B : Rate (Config Q n)}

theorem message_marks (H : Window W a b) (ht : 0 ≤ T) (μ : Trial Q) :
    Marked (messages T W μ) a b := by
  rw [messages_eq]
  refine (marked_sum univ H.pos.le H.one (fun j _ => ?_)).scale ht
  exact ⟨slot_valid H.one H.bound μ j,H.pos.le,
    Supports.push_map ((av_mean μ).iid k).pos (slice_u W j) fun u _ => slice_mem H.mem u j⟩

theorem pooled_bary [NeZero n] {ρ : Trial (Config Q n)} (hr : Bary (iid p n) ρ) :
    Bary p (pooled p ρ) := by
  intro c
  rw [av_pooled _ _ (Dist.continuous_apply c)]
  have he (i : Fin n) : av ρ (fun q => marg q i c) = p c := by
    classical
    change av ρ (fun q => q.E fun z => if z i = c then 1 else 0) = _
    rw [hr.linear]
    exact congrArg (fun q : Dist Q => q c) (iid_marg p i)
  simp only [empirical_test _ (Dist.continuous_apply c),Dist.E]
  rw [av_sum (f:=fun q i => Dist.uniform (Fin n) i * marg q i c) univ
    (fun i _ => continuous_const.mul ((Dist.continuous_apply c).comp (marg_ct i)))]
  simp only [av_left,he]
  exact (Dist.uniform (Fin n)).const _

theorem av_sites_gain [NeZero n] (p : Dist Q) (ρ : Trial (Config Q n)) (r : Regular K) :
    av ρ (gain (sites n K)) = n * av (pooled p ρ) (gain K) := by
  have he (v : Q → ℝ) : ∑ i : Fin n, probe ρ (liftSite i v) = n * probe (pooled p ρ) v := by
    have hh := av_gain_site p ρ v
    rw [((point_reg v).sites_reg n).gain_av,sites_apply] at hh
    exact hh
  rw [(r.sites_reg n).gain_av,r.gain_av,sites_apply,← r.sum univ
    (f:=fun i v => probe ρ (liftSite i v)) (fun i _ => (probe_ct ρ).comp (liftSite_ct i))]
  simp only [he]
  exact r.left _ (probe_ct _)

theorem blend_pin (A B : Rate (Config Q n)) (K : Rate Q) (N : ℕ) (h s : ℝ) (i : ℕ) :
    blend (pinned A K N h i) (pinned B K N h i) s =
    pinned (blend A B s) K N h i := by
  simp only [blend,pinned,smul_add,add_add_add_comm (a:=(1-s) • A),← add_smul,
    sub_add_cancel,one_smul]

theorem grid_rightRate {F : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {s : ℝ}
    (N : ℕ) (hh : ∀ i, RightRate (F i) s (c i)) :
    RightRate (fun x => grid N (fun i => F i x)) s (grid N c) := by
  have ht := (tendsto_finsetSum (range N) (f:=fun i u => (F i (s+u)-F i s)/u)
    (a:=c) (fun i _ => hh i)).div_const (N:ℝ)
  refine ht.congr' (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← grid_sub,grid,← sum_div,div_right_comm]

theorem pin_compare [NeZero N] (ra : Valid A b) (rb : Valid B b) (l : Valid K b)
    (hb : 2 ≤ b) (hh : 0 ≤ h) (p : Dist (Config Q n)) {d : ℝ}
    (hd : ∀ s ∈ Set.Ico (0:ℝ) 1, let ρ := smooth p (blend A B s) K N h
      d ≤ av ρ (gain B) - av ρ (gain A)) :
    d ≤ avgCost p N (pinned B K N h) - avgCost p N (pinned A K N h) := by
  let F := fun s => avgCost p N (pinned (blend A B s) K N h)
  have hc : ContinuousOn F (Set.Icc (0:ℝ) 1) := by
    refine (continuousOn_finsetSum _ (fun i _ => ?_)).div_const _
    simp only [← blend_pin]
    exact (pinned_valid ra l hb hh N i).blend_ct (pinned_valid rb l hb hh N i) p
  have he : ∀ s ∈ Set.Ico (0:ℝ) 1, ∃ d', RightRate F s d' ∧ d ≤ d' := by
    intro s hs
    specialize hd s hs
    refine ⟨_,?_,hd⟩
    rw [smooth,av_gridLaw _ _ _ rb.gain_ct,av_gridLaw _ _ _ ra.gain_ct,← grid_sub]
    apply grid_rightRate (F:=fun i u => cost p (pinned (blend A B u) K N h i))
    intro i
    simp only [← blend_pin]
    have hi := (pinned_valid ra l hb hh N i).blend_rate (pinned_valid rb l hb hh N i) p hs
    have he {A : Rate (Config Q n)} (ρ : Trial (Config Q n)) (r : Valid A b) :
        av ρ (gain (pinned A K N h i)) =
          av ρ (gain A) + av ρ (gain (sites n (exposure K N h i))) :=
      av_add ρ r.gain_ct ((exposure_valid l hb hh N i).sites_valid n).gain_ct
    rw [he _ rb,he _ ra,add_sub_add_right_eq_sub] at hi
    exact hi
  simpa only [F,sub_zero,one_mul,blend_one,blend_zero] using rate_lower zero_le_one hc he

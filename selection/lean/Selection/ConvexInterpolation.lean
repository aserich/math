module
public import Selection.ConvexGrid

/-! Convex interaction: no fixed-point restriction in the lower bound. -/
@[expose] public section
open Real Finset Filter Topology
noncomputable section
namespace Selection
variable {Q : Type} [Fintype Q] {n k N : ℕ} {a b h T ε : ℝ} {μ : Trial Q} {p : Dist Q}
  {W : Config Q k → ℝ} {X K : Rate Q} {A B : Rate (Config Q n)}
  {J : Type} [Fintype J] {V : J → Q → ℝ}

omit [Fintype Q] in
theorem graph_idle [NeZero n] (W : Config Q k → ℝ) (X : Rate Q) :
    full n W 0 X = sites n X := by
  simp [full,graph_eq]

theorem convex_path [NeZero n] (W : Config Q k → ℝ) (T : ℝ) (X : Rate Q) (μ : Trial Q)
    (s : ℝ) :
    blend (sites n (X + messages T W μ)) (full n W T X) s =
    full n W (s*T) (X + messages ((1-s)*T) W μ) := by
  simp only [blend,sites_add,full,messages_eq,sites_scale,graph_eq]
  ext f
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem convex_difference [NeZero n] (bx : Valid X b) (H : Window W a b) (ht : 0 ≤ T)
    (μ : Trial Q) (p : Dist Q) (ρ : Trial (Config Q n)) :
    av ρ (gain (full n W T X)) - av ρ (gain (sites n (X + messages T W μ))) =
    n * T * (av ρ (gain (graphUnit W)) - cross W μ (pooled p ρ)) := by
  have hh : av ρ (gain (full n W T X)) = av ρ (gain (graphRate W T)) +
      av ρ (gain (sites n X)) :=
    av_add ρ (graph_valid H.one H.bound ht).gain_ct (bx.sites_valid n).gain_ct
  rw [hh,av_gain_graph,av_sites_gain p ρ bx.toRegular,
    av_sites_gain p ρ (bx.plus (messages_valid H.one H.bound ht μ)).toRegular,
    av_gain_add bx.toRegular]
  ring

theorem convex_lower [NeZero n] [NeZero N] (bx : Marked X a b) (H : Window W a b)
    (g : Mesh V a b ε) (ht : 0 ≤ T) (hh : 0 ≤ h) (he : 0 < ε)
    (hn : NoContact p n W V T (mass X + T*k) a b h ε N)
    (cv : ConvexInteraction p W) (hm : Bary p μ) :
    value p W T X μ ≤ avgFree p n W T X (netRate V) N h + T * penalty k ε := by
  let L := X + messages T W μ
  have l := bx.plus (message_marks H ht μ)
  have r := (g.marked H.pos.le H.one).toValid
  have hf := full_valid (n:=n) bx.toValid H.bound ht
  have h0 := cost_le_avg p n N H l.toValid r le_rfl hh
  rw [avgFree,graph_idle,le_div_iff₀ (cast_pos n)] at h0
  let d := (n:ℝ)*T * (-((k:ℝ)-1)*energy W μ - penalty k ε)
  have hc : d ≤ avgCost (iid p n) N (pinned (full n W T X) (netRate V) N h) -
      avgCost (iid p n) N (pinned (sites n L) (netRate V) N h) := by
    refine pin_compare (l.toValid.sites_valid n) hf r H.high hh _ ?_
    intro s hs
    dsimp only [L]
    rw [convex_path,convex_difference bx.toValid H ht μ p]
    have ht' : s*T ∈ Set.Icc 0 T := ⟨mul_nonneg hs.1 ht,mul_le_of_le_one_left ht hs.2.le⟩
    have hu := bx.plus (message_marks H (mul_nonneg (sub_nonneg.mpr hs.2.le) ht) μ)
    have hmass : mass (X + messages ((1-s)*T) W μ) ≤ mass X + T*k := by
      rw [mass_add,messages_mass]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left ht (sub_le_self _ hs.1)) (by positivity))
    have hr := pooled_bary (smoothed_bary
      (full_valid (n:=n) hu.toValid H.bound ht'.1) r H.high hh N (iid p n))
    have hz := hn _ _ hu hmass ht' _ (fun i => le_add_of_nonneg_right he.le)
    have hsupp := cv.support hm hr
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg n) ht)
    dsimp only [smoothed] at hz
    linarith only [hsupp,hz]
  unfold L d at hc
  rw [value,avgFree,← sub_le_iff_le_add,le_div_iff₀ (cast_pos n)]
  linarith

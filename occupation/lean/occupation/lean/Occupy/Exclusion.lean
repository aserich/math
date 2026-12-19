module
public import Occupy.DiscreteLimit
public import Occupy.Simple

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L h : ℕ} {e : Ports n d ≃ Ports m k}
open scoped Classical

def avoid (h : ℕ) (A : Batch r s d) := univ.filter (NoCycles h : Wire A → Prop)

theorem avoid_limit (P : Params r s d) (h : ℕ) :
    Tendsto (fun X => prob univ (fun e => e ∈ avoid h X))
      (large r s d) (𝓝 (noRate d (r+s) h)) := by
  refine (no_limit P h).congr fun X => prob_congr fun e _ => by simp [avoid]

theorem many_avoid (P : Params r s d) (h : ℕ) :
    ∀ᶠ X in large r s d, (avoid h X).Nonempty := by
  filter_upwards [(avoid_limit P h).eventually (lt_mem_nhds (exp_pos _))] with X hX
  by_contra hg
  rw [not_nonempty_iff_eq_empty] at hg
  simp [hg,prob,av] at hX

theorem av_condition {I : Type} (R S : Finset I) (F : I → ℝ) :
    av (R.filter (fun i => i ∈ S)) F =
      av R (fun i => if i ∈ S then F i else 0) / prob R (fun i => i ∈ S) := by
  rw [prob_card,av,av,← sum_filter]
  by_cases h : R.card = 0
  · simp [card_eq_zero.mp h]
  rw [div_div_div_cancel_right₀ (by positivity : (R.card:ℝ) ≠ 0)]

theorem av_leave (I : Type) [Fintype I] (S : Finset I) (F : I → ℝ) :
    av S F = av univ (fun i => if i ∈ S then F i else 0) / prob univ (fun i => i ∈ S) := by
  rw [← av_condition,filter_mem_eq_inter,univ_inter]

def counts (h L : ℕ) (e : Ports n d ≃ Ports m k) (i : Fin L) :=
  ((isolated (h+L) e ∅).filter fun R => spanLen R = h+i.val+1).card

theorem group_cycles (h0 : NoCycles h e) (L : ℕ) (u : ℕ → ℝ) :
    generating (h+L) u e =
      ∏ i : Fin L, (1+u (h+i.val+1)) ^ counts h L e i := by
  have hm (R) (hr : R ∈ isolated (h+L) e ∅) :
      h < spanLen R ∧ spanLen R ≤ h+L := by
    obtain ⟨⟨hc,hl⟩,ha,_⟩ := in_isolated.mp hr
    exact ⟨lt_of_not_ge fun hg => h0 R (in_short.mpr ⟨hc,hg⟩) ha,hl⟩
  have hw (R) (hr : R ∈ isolated (h+L) e ∅) : spanLen R - (h+1) ∈ range L := by
    have := hm R hr
    rw [mem_range]
    omega
  rw [generating,← prod_fiberwise_of_maps_to hw (fun R => 1+u (spanLen R)),prod_range]
  apply prod_congr rfl
  intro i _
  rw [counts,← prod_const]
  have hg (R) (hr : R ∈ isolated (h+L) e ∅) :
      spanLen R - (h+1) = i.val ↔ spanLen R = h+i.val+1 := by
    have := hm R hr
    omega
  rw [filter_congr hg]
  exact prod_congr rfl fun R hr => by rw [(mem_filter.mp hr).2]

theorem exclusion_zero (he : Spaced (h+L) e) (h0 : ¬NoCycles h e)
    (u : ℕ → ℝ) (hu : ∀ i ≤ h, u i = -1) :
    generating (h+L) u e = 0 := by
  unfold NoCycles at h0
  push Not at h0
  obtain ⟨R,hr,ha⟩ := h0
  obtain ⟨hc,hl⟩ := in_short.mp hr
  have hh : Short (h+L) R := ⟨hc,hl.trans (Nat.le_add_right _ _)⟩
  exact prod_eq_zero (in_isolated.mpr ⟨hh,ha,he R (in_short.mpr hh) ha,apart_nil _⟩)
    (by rw [hu _ hl];norm_num)
end
end Occupy

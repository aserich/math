module
public import Occupy.SeparateCycles

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}

open scoped Classical
variable {e : Ports n d ≃ Ports m k}

theorem nil_generator (L : ℕ) (e : Ports n d ≃ Ports m k) :
    generating L (fun _ => -1) e = if isolated L e ∅ = ∅ then 1 else 0 := by
  by_cases h : isolated L e ∅ = ∅
  · simp [generating,h]
  rw [ite_eq_right h,generating]
  obtain ⟨R,hr⟩ := nonempty_iff_ne_empty.mpr h
  exact prod_eq_zero hr (by simp)

theorem NoCycles.nil (h : NoCycles L e) : isolated L e ∅ = ∅ := by
  by_contra hn
  obtain ⟨R,hr⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨hs,ha,_⟩ := in_isolated.mp hr
  exact h R (in_short.mpr hs) ha

theorem no_if_spaced (h : isolated L e ∅ = ∅) (g : Spaced L e) : NoCycles L e := by
  intro R hr ha
  have ht := in_isolated.mpr ⟨in_short.mp hr,ha,g R hr ha,apart_nil _⟩
  rw [h] at ht
  exact notMem_empty _ ht

theorem spacing_limit (P : Params r s d) (L : ℕ) :
    Tendsto (fun X => prob (univ : Finset (Wire X)) (fun e => ¬Spaced L e))
      (large r s d) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nn _ _) ?_
    ((tendsto_const_nhds (x:=markedError d (r+s) 1 L)).div_atTop (manyR r s d))
  filter_upwards [(many _ _ _).eventually (eventually_ge_atTop (2*(2*L+2*L)))] with X h
  have hg := (singleColor P X).unspaced L h
  rw [single_all] at hg
  exact hg

def noRate (d k L : ℕ) := exp (activity d k 1 L (fun _ => -1))

theorem no_limit (P : Params r s d) (L : ℕ) :
    Tendsto (fun X => prob (univ : Finset (Wire X)) (NoCycles L)) (large r s d)
      (𝓝 (noRate d (r+s) L)) := by
  have he : Tendsto (fun X => prob (univ : Finset (Wire X)) (fun e => isolated L e ∅ = ∅))
      (large r s d) (𝓝 (noRate d (r+s) L)) := by
    refine (ordinary_generating P L (fun _ => -1)).congr fun X => av_congr fun e _ => ?_
    rw [nil_generator]
    split_ifs <;> rfl
  have hg := he.sub (spacing_limit P L)
  rw [sub_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg he ?_ ?_
  · intro X
    rw [sub_le_iff_le_add]
    refine le_trans (prob_mono ?_) (prob_union _ _ _)
    intro e _ hh
    exact or_iff_not_imp_right.mpr fun hn => no_if_spaced hh (not_not.mp hn)
  · intro X
    exact prob_mono fun _ _ h => NoCycles.nil h
end
end Occupy

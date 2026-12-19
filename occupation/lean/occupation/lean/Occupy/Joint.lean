module
public import Occupy.TwoLimits

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L h : ℕ} {e : Wire A}
open scoped Classical

variable {M : ℕ}

def cycles (h M : ℕ) (e : Ports n d ≃ Ports m k) (i : Fin M) :=
  ((short n d m k (h+M)).filter fun R => assigned R e ∧ spanLen R = h+i.val+1).card

def initial (M : ℕ) (x : Fin L → ℕ) (i : Fin M) :=
  if hi : i.val < L then x ⟨i.val,hi⟩ else 0

theorem initial_counts (he : Spaced (h+L) e) (hm : M ≤ L) :
    cycles h M e = initial M (counts h L e) := by
  funext i
  have hi := lt_of_lt_of_le i.isLt hm
  rw [cycles,initial,dite_eq_left hi,counts]
  congr 1
  ext R
  rw [mem_filter,mem_filter,in_isolated,in_short]
  constructor
  · rintro ⟨⟨hc,_⟩,ha,hg⟩
    have hh : Short (h+L) R := ⟨hc,by omega⟩
    exact ⟨⟨hh,ha,he R (in_short.mpr hh) ha,apart_nil _⟩,hg⟩
  rintro ⟨⟨⟨hc,_⟩,ha,_⟩,hg⟩
  change spanLen R = h+i.val+1 at hg
  exact ⟨⟨hc,by omega⟩,ha,hg⟩

theorem conditional_spacing (P : Params r s d) (h L : ℕ) :
    Tendsto (fun X => prob (avoid h X) (fun e => ¬Spaced L e)) (large r s d) (𝓝 0) := by
  have h0 : 0 < noRate d (r+s) h := exp_pos _
  have g := (spacing_limit P L).div (avoid_limit P h) h0.ne'
  rw [zero_div] at g
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nn _ _) ?_ g
  filter_upwards [(avoid_limit P h).eventually (lt_mem_nhds h0)] with X he
  exact (le_div_iff₀ he).mpr (prob_submodel (subset_univ (avoid h X)) _)

def finiteLaw (d k h L : ℕ) (f : (Fin M → ℕ) → ℝ → ℝ) :=
  ∑' x, independent (means d k h L) x * f (initial M x) (likelihood d k h L x)

def jointLaw (h : ℕ) (f : (Fin M → ℕ) → ℝ → ℝ) (A : Batch r s d) :=
  av (avoid h A) fun e => f (cycles h M e) (normalized h A e)

def plugIn (h L : ℕ) (f : (Fin M → ℕ) → ℝ → ℝ) (A : Batch r s d) :=
  av (avoid h A) fun e => f (initial M (counts h L e)) (likelihood d (r+s) h L (counts h L e))

theorem plugIn_error (h : ℕ) (hM : M ≤ L) (f : (Fin M → ℕ) → ℝ → ℝ)
    (hf : ∀ i x, |f i x| ≤ 1) (hl : ∀ i x y, |f i x - f i y| ≤ |x-y|) (A : Batch r s d) :
    dist (jointLaw h f A) (plugIn h L f A) ≤
      av (avoid h A) (fun e => |normalized h A e - likelihood d (r+s) h L (counts h L e)|) +
        2 * prob (avoid h A) (fun e => ¬Spaced (h+L) e) := by
  rw [Real.dist_eq,jointLaw,plugIn,← av_sub,prob,← mul_av,← av_add]
  refine (av_abs _ _).trans (av_mono ?_)
  intro e _
  by_cases he : Spaced (h+L) e
  · rw [initial_counts he hM,ite_eq_right (not_not.mpr he),mul_zero,add_zero]
    exact hl _ _ _
  rw [ite_eq_left he,mul_one]
  exact (abs_sub _ _).trans ((add_le_add (hf _ _) (hf _ _)).trans (by
    rw [show (1:ℝ)+1=2 by norm_num]
    exact le_add_of_nonneg_left (abs_nonneg _)))

/-- Joint distribution of the normalized number of solutions and any fixed
    set of initial cycle counts, after excluding any fixed prefix of lengths. -/
theorem joint_limit (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    (f : (Fin M → ℕ) → ℝ → ℝ) (hf : ∀ i x, |f i x| ≤ 1) (hl : ∀ i x y, |f i x - f i y| ≤ |x-y|) :
    ∃ z, Tendsto (fun L => finiteLaw d (r+s) h L f) atTop (𝓝 z) ∧
      Tendsto (jointLaw h f) (large r s d) (𝓝 z) := by
  let : (large r s d).NeBot := large_nonempty P.hd
  apply limits_agree
  intro ε hε
  have he : 0 < ε/4 := by linarith
  filter_upwards [normalized_close P sub h he,eventually_ge_atTop M] with L hL hM
  have hh : Tendsto (plugIn h L f) (large r s d) (𝓝 (finiteLaw d (r+s) h L f)) :=
    (erased_counts P h L (fun x => f (initial M x) (likelihood d (r+s) h L x))
      (fun x => hf _ _)).limit
  filter_upwards [hL,(conditional_spacing P h (h+L)).eventually (gt_mem_nhds he),
    Metric.tendsto_nhds.mp hh _ he] with X hu hv hw
  refine (dist_triangle _ (plugIn h L f X) _).trans_lt ((add_le_add_left
    (plugIn_error h hM f hf hl X) _).trans_lt ?_)
  linarith only [hu,hv,hw]
end
end Occupy

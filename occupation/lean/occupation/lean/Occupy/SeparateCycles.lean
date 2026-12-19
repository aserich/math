module
public import Occupy.WiringLimit

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ}
variable {e : Ports n d ≃ Ports m k}
variable (p : Paint n d m k w)

open scoped Classical

def Spaced (L : ℕ) (e : Ports n d ≃ Ports m k) :=
  ∀ R ∈ short n d m k L, assigned R e → Clean L R e

def NoCycles (L : ℕ) (e : Ports n d ≃ Ports m k) :=
  ∀ R ∈ short n d m k L, ¬assigned R e

def markedError (d k q L : ℕ) :=
  exp ((2:ℝ)*L) * errorCount d k (2*L) L * ceiling d k q L (fun _ => 1)

namespace Paint
theorem unclean (L : ℕ) (hv : Valid T p.f p.g) (ht : T.card ≤ 2*L)
    (hm : 2*(2*L+2*L) ≤ m) :
    prob (extW p.f p.g T) (fun e => ¬Clean L T e) ≤ errorCount d k (2*L) L / (m:ℝ) := by
  have he : (0:ℝ) < (extW p.f p.g T).card := by
    exact_mod_cast card_pos.mpr (hv.nonempty p.balanced)
  have h := dirty_count ht hm p.balanced p.lower
  rw [prob_card,div_le_div_iff₀ he (show (0:ℝ)<m by exact_mod_cast p.hm),mul_comm _ (m:ℝ)]
  exact_mod_cast h

theorem unspaced (L : ℕ) (hm : 2*(2*L+2*L) ≤ m) :
    prob (box p.f p.g) (fun e => ¬Spaced L e) ≤ markedError d k (Fintype.card C) L / m := by
  let G (R : Pattern n d m k) (e : Ports n d ≃ Ports m k) :=
    if ¬Clean L R e then (1:ℝ) else 0
  let F (e : Ports n d ≃ Ports m k) (R : Pattern n d m k) :=
    if ∀ a ∈ R, e a.1 = a.2 then G R e else 0
  have hn (e R) : 0 ≤ F e R := by unfold F G; split_ifs <;> norm_num
  have hh : prob (box p.f p.g) (fun e => ¬Spaced L e) ≤
      av (box p.f p.g) (fun e => ∑ R ∈ p.ready L ∅, F e R) := by
    refine prob_cover (fun e _ => sum_nonneg fun R _ => hn e R) ?_
    intro e he hg
    unfold Spaced at hg
    push Not at hg
    obtain ⟨R,hr,ha,hc⟩ := hg
    have hu := p.in_ready.mpr ⟨in_short.mp hr,apart_nil _,
      (Valid.of_assigned ha (in_box.mp he)).colors⟩
    refine le_trans ?_ (single_le_sum (f:=F e) (fun _ _ => hn e _) hu)
    unfold F G
    unfold assigned at ha
    rw [ite_eq_left ha,ite_eq_left hc]
  rw [av_sum] at hh
  let B := exp ((2:ℝ)*L) * ((errorCount d k (2*L) L:ℝ)/m)
  have hb : 0 ≤ B := by unfold B; positivity
  refine hh.trans ?_
  rw [markedError,show ∀ x : ℝ, exp ((2:ℝ)*L) * errorCount d k (2*L) L * x / m =
      x * B by intro x; unfold B; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.ready_abs ∅ L (fun _ => 1)) hb)
  rw [sum_mul]
  apply sum_le_sum
  intro R hr
  obtain ⟨hs,ha,hc⟩ := p.in_ready.mp hr
  have hv := hs.1.valid hc
  have hg := (ha.valid (Valid.empty _ _) hv).insert_average ha.disjoint p.balanced p.pop_pos (G R)
  rw [inflation_empty,extW_empty,one_mul,empty_union] at hg
  rw [one_mul,abs_of_nonneg (base_nn _ _)]
  refine hg.trans_le (mul_le_mul_of_nonneg_left ?_ (base_nn _ _))
  have hi := hv.inflation_exp.trans (show exp R.card ≤ exp ((2:ℝ)*L) from
    exp_le_exp.mpr (by exact_mod_cast hs.card))
  have hw : av (extW p.f p.g R) (G R) = prob (extW p.f p.g R) (fun e => ¬Clean L R e) :=
    av_congr fun e _ => by by_cases h : Clean L R e <;> simp [G,h]
  rw [hw]
  exact mul_le_mul hi (p.unclean L hv hs.card hm) (prob_nn _ _) (exp_pos _).le
end Paint
end
end Occupy

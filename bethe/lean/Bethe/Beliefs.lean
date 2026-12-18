module
public import Bethe.Budget
public import Bethe.Kernel

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

def pair (e : G.E) (A : Finset G.E) : Dist (Bool × Bool) :=
  let L := coin _ ((M.clr_allowed (G.left e) A).unit M.hc)
  let R := coin _ ((M.clr_allowed (G.right e) A).unit M.hc)
  if G.conn A (G.left e) (G.right e) then diagonal L else L.prod R

def observe (e : G.E) (A : Finset G.E) := tagged (decide (e ∈ A)) (M.pair e A)

def belief (e : G.E) (F H : Finset G.E) := (M.law F H).bind (M.observe e)

theorem clr_same (h : G.conn A (G.left e) (G.right e)) :
    M.clr (G.left e) A = M.clr (G.right e) A := by unfold clr color; rw [h.comp_eq]

theorem pair_coupled (e : G.E) (A : Finset G.E) :
    Coupled (M.clr (G.left e) A) (M.clr (G.right e) A) (M.pair e A) := by
  unfold pair
  dsimp only
  split
  next h =>
    constructor
    · intro f
      rw [diagonal,Dist.image_E]
      exact mean_eq _ _
    intro f
    rw [diagonal,Dist.image_E,← M.clr_same h]
    exact mean_eq _ _
  exact independent _ _

theorem observe_H (e : G.E) (A : Finset G.E) :
    (M.observe e A).H = h (M.clr (G.left e) A) + h (M.clr (G.right e) A) -
      (if G.conn A (G.left e) (G.right e) then h (M.clr (G.left e) A) else 0) := by
  rw [observe,tagged_H];unfold pair;dsimp only;split
  next ha => rw [diagonal_H,← M.clr_same ha];ring
  rw [H_indep,sub_zero]

theorem first_yes (e : G.E) (A : Finset G.E) :
    (M.observe e A).yes Obs.first = M.clr (G.left e) A := by
  rw [observe,tagged,Dist.yes,Dist.image_E]
  exact ((M.pair_coupled e A).left up).trans (yes_right _)

theorem second_yes (e : G.E) (A : Finset G.E) :
    (M.observe e A).yes Obs.second = M.clr (G.right e) A := by
  rw [observe,tagged,Dist.yes,Dist.image_E]
  exact ((M.pair_coupled e A).right up).trans (yes_right _)

theorem left_belief (e : G.E) (F H : Finset G.E) :
    (M.belief e F H).yes Obs.first = M.plusMean (G.left e) F H := by
  simp only [belief,Dist.bind_yes,first_yes,plusMean]

theorem right_belief (e : G.E) (F H : Finset G.E) :
    (M.belief e F H).yes Obs.second = M.plusMean (G.right e) F H := by
  simp only [belief,Dist.bind_yes,second_yes,plusMean]

theorem bit_closed (he : e ∉ F) (hh : e ∉ H) :
    (M.belief e F H).yes Obs.bit = 0 := by
  rw [belief,Dist.bind_yes]
  refine (M.law_eq (g:=fun _ => 0) ?_).trans (Dist.const _ _)
  intro A hA
  have hn : e ∉ A := fun h => he (hA h)
  simp [observe,tagged_yes,hn,hh,up]

theorem bit_open (F H : Finset G.E) (e : G.E) :
    (M.belief e F (insert e H)).yes Obs.bit = 1 := by
  rw [belief,Dist.bind_yes]
  refine (M.law_eq (g:=fun _ => 1) ?_).trans (Dist.const _ _)
  intro A _
  simp [observe,tagged_yes,up]

theorem belief_empty (e : G.E) (H : Finset G.E) :
    M.belief e ∅ H = M.observe e H := by
  apply Dist.ext
  intro z
  rw [belief,Dist.bind_apply,law_empty]

theorem belief_mix (S : Step G) (e : G.E) :
    Mix (S.p M) (M.belief e S.before S.H) (M.belief e S.F S.H) (M.belief e S.F S.after) :=
  fun z => S.split M (fun Y => M.observe e Y z)

def betheH (F H : Finset G.E) := (∑ e, (M.belief e F H).H) -
  ∑ i, ((G.degree i:ℝ)-1)*h (M.plusMean i F H)

theorem bethe_drop (S : Step G) {d R : ℕ} {η δ : ℝ} (hd : G.bounded d) (hR : 0 < R)
    (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η) (hδ : 0 < δ) :
    h (S.p M) ≤ S.drop M M.betheH + S.drop M (M.reserve d R δ) +
      rateCost d R M.c η δ * S.drop M M.variance := by
  let y (e : G.E) := S.drop M (fun F H => (M.belief e F H).H)
  have h1 : h (S.p M) ≤ y S.e := by
    have hh := Mix.data (S.prob M) (M.belief_mix S S.e) Obs.bit
    rw [M.bit_closed S.fresh S.unpinned,Step.after,bit_open,info_bit] at hh
    exact hh
  have hl (e : G.E) : S.siteGain M (G.left e) ≤ y e := by
    have hh := Mix.data (S.prob M) (M.belief_mix S e) Obs.first
    rw [left_belief,left_belief] at hh
    exact hh
  have hr (e : G.E) : S.siteGain M (G.right e) ≤ y e := by
    have hh := Mix.data (S.prob M) (M.belief_mix S e) Obs.second
    rw [right_belief,right_belief] at hh
    exact hh
  have he := S.entropy_step M hd hR hη hη' hb hδ y h1 hl hr
  unfold betheH
  rw [Step.drop_sub,S.drop_sum M (fun e F H => (M.belief e F H).H),
    S.drop_sum M (fun i F H => ((G.degree i:ℝ)-1)*h (M.plusMean i F H))]
  simp only [Step.drop_mul,S.drop_site]
  exact he

end
end Bethe.Model

module
public import Bethe.PortMap

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable (G : Graph) {r d R s : ℕ}

def Clean (R : ℕ) := ∀ v, G.Forest (G.ball v R)
def awayBad (R : ℕ) := univ.filter (fun e => ¬ G.Bad R (G.left e) ∧ ¬ G.Bad R (G.right e))
def damage (R s : ℕ) := (G.bad R).biUnion (fun v => G.ball v (s+1))

variable {G}

theorem Clean.mono (h : G.Clean R) (hr : r ≤ R) : G.Clean r :=
  fun v => (h v).sub fun _ hu => mem_ball.mpr ((mem_ball.mp hu).mono hr)
theorem Clean.none (h : G.Clean R) : G.badN R = 0 := by
  have he : G.bad R = ∅ := eq_empty_of_forall_notMem fun v hv => (mem_bad.mp hv) (h v)
  simp [badN,he]

theorem isolated {v : G.V} (h : ∀ e, ¬ G.touch e v) (r : ℕ) {u : G.V}
    (hu : G.close v r u) : u = v := by
  induction hu with
  | self => rfl
  | hop _ he ih => obtain ⟨e,he⟩ := he;exact (h e (ih ▸ he.ends.1)).elim

theorem clean_sub (G : Graph) (R : ℕ) : (G.keepEdges (G.awayBad R)).Clean R := by
  let F := G.awayBad R
  intro v S hs hn
  by_cases hv : G.Bad R v
  · have hh (e : ↥F) : ¬ (G.keepEdges F).touch e v := by
      obtain ⟨hl,hr⟩ := (mem_filter.mp e.property).2
      exact fun he => he.elim (fun h => hl (h ▸ hv)) (fun h => hr (h ▸ hv))
    have he : (G.keepEdges F).inner S = ∅ := eq_empty_of_forall_notMem fun e h =>
      hh e (Or.inl (isolated hh R (mem_ball.mp (hs (mem_inner.mp h).1))))
    rw [he,card_empty];exact card_pos.mpr hn
  have hl : S ⊆ G.ball v R := by
    intro u hu
    refine mem_ball.mpr ((mem_ball.mp (hs hu)).map (f:=id) ?_)
    rintro i j ⟨e,he⟩;exact ⟨e.val,he⟩
  have hh : ((G.keepEdges F).inner S).map (includeEdge F) ⊆ G.inner S := by
    intro e he;obtain ⟨j,hj,rfl⟩ := mem_map.mp he
    exact mem_inner.mpr (mem_inner.mp hj)
  simpa only [card_map] using (card_le_card hh).trans_lt (not_not.mp hv _ hl hn)

theorem sub_bound (hd : G.bounded d) (F : Finset G.E) : (G.keepEdges F).bounded d := by
  intro v
  rw [sub_degree]
  exact (sum_le_sum_of_subset (subset_univ _)).trans (hd v)

theorem damage_bound (hd : G.bounded d) (R s : ℕ) :
    ((G.damage R s).card:ℝ) ≤ G.badN R * ((d:ℝ)+1)^(s+1) := by
  have hh : (G.damage R s).card ≤ (G.bad R).card * (d+1)^(s+1) :=
    card_biUnion_le.trans ((sum_le_sum fun u _ => ball_bound hd u (s+1)).trans_eq (by simp))
  unfold badN;exact_mod_cast hh

theorem safe {v x : G.V} (hv : v ∉ G.damage R s) (hx : G.close v s x)
    (e : G.E) (he : G.touch e x) : e ∈ G.awayBad R := by
  have ha (u : G.V) (hu : G.touch e u) : ¬ G.Bad R u :=
    fun h => hv (mem_biUnion.mpr ⟨u,mem_bad.mpr h,
      mem_ball.mpr (close_symm (hx.trans (close_inc e he hu)))⟩)
  exact mem_filter.mpr ⟨mem_univ _,ha _ (.inl rfl),ha _ (.inr rfl)⟩

theorem safe_next {v x : G.V} (hv : v ∉ G.damage R (s+1)) (hx : G.close v 1 x) :
    x ∉ G.damage R s := by
  intro h
  obtain ⟨u,hu,hh⟩ := mem_biUnion.mp h
  exact hv (mem_biUnion.mpr ⟨u,hu,mem_ball.mpr ((mem_ball.mp hh).trans (close_symm hx))⟩)

end
end Bethe.Graph

namespace Bethe.Model
noncomputable section
open Real Finset Graph MeasureTheory
open scoped Classical

variable {G : Graph} (M : Model G) {d r R : ℕ}

theorem safe_code (P : Paint) (x : G.V) (hv : x ∉ G.damage R r) :
    (M.retain (G.awayBad R)).unroll.code P r x = M.unroll.code P r x := by
  induction r generalizing x with
  | zero =>
    have e := keepPort (safe hv (.self _))
    have hd := ((M.retain _).unroll_degree x).trans ((degree_map e).trans (M.unroll_degree x).symm)
    exact congrArg number (Prod.ext rfl hd)
  | succ r ih =>
    refine code_ports (ih x (safe_next hv (.self _))) (keepPort (safe hv (.self _))) (fun _ => rfl)
      (fun z => ih _ (safe_next hv ?_))
    have he := (G.keepEdges (G.awayBad R)).dart_link z.val
    rw [mem_ports.mp z.property] at he
    exact Near.one ⟨z.val.1.val,he⟩

theorem safe_test (P : Paint) (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (R r : ℕ) :
    |(M.retain (G.awayBad R)).unroll.test P r f - M.unroll.test P r f| ≤
      (G.damage R r).card * 2 / G.n := by
  let N := M.retain (G.awayBad R)
  have he (v : G.V) : |f (N.unroll.code P r v) - f (M.unroll.code P r v)| ≤
      if v ∈ G.damage R r then 2 else 0 := by
    split
    · exact (abs_sub _ _).trans (by linarith only [hf (N.unroll.code P r v),hf (M.unroll.code P r v)])
    next h => rw [show N.unroll.code P r v = _ from M.safe_code P v h,sub_self,abs_zero]
  unfold Bethe.Tree.test
  erw [unroll_integral,unroll_integral]
  rw [← sub_div,abs_div,abs_of_pos G.n_pos,← sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (s:=univ) (fun v _ => he v)).trans_eq (by simp))) G.n_pos.le

end
end Bethe.Model

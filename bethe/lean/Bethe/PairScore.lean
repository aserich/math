module
public import Bethe.PairCluster

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}
variable {u : Tape} {w : Labels.Ω} {L : Law c W} {r : ℕ}


open OrderBall
namespace Direct

variable (R : Rule r)

def observed (v : Exp c W) : Root c W := (openGraph R v.1.1 v.2,v.1.2)
abbrev Component (v : Exp c W) := SiteSet (observed R v)

def total (x : Root c W) := ∑' j : SiteSet x, ENNReal.ofReal (x.1.b j.val)

def bonus (x : Root c W) :=
  (volume x).toReal⁻¹ * log (1+c*exp (-(total x).toReal))

def vertex (v : Exp c W) := v.1.1.b v.1.2 + bonus (observed R v)

def incident (v : Exp c W) :=
  ∑ j ∈ v.1.1.near v.1.2, reward (v.1.1.w v.1.2 j) (probability R v.1.1 v.2 v.1.2 j)

/-- Full expectation with original vertices, edge labels on unordered
pairs and the component of the root in the retained graph. -/
def V (L : Law c W) := Tree.extendedPair (experiment L) (vertex R) (incident R)

theorem infinite_case (v : Exp c W) [Infinite (Component R v)] :
    bonus (observed R v) = 0 := by
  have he : volume (observed R v) = ∞ := by
    change (ENat.card (Component R v) : ℝ≥0∞) = ∞
    rw [ENat.toENNReal_eq_top, ENat.card_eq_top]
    infer_instance
  simp [bonus,he]

theorem finite_case (v : Exp c W) [Fintype (Component R v)] :
    bonus (observed R v) = (Fintype.card (Component R v) : ℝ)⁻¹ *
      log (1+c*exp (-(∑ j : Component R v, v.1.1.b j.val))) := by
  have he : volume (observed R v) = (Fintype.card (Component R v) : ℝ≥0∞) := by
    change (ENat.card (Component R v) : ℝ≥0∞) = _
    rw [ENat.card_eq_coe_fintype_card,ENat.toENNReal_coe]
  have hs : total (observed R v) =
      ENNReal.ofReal (∑ j : Component R v, v.1.1.b j.val) := by
    rw [total,tsum_fintype,ENNReal.ofReal_sum_of_nonneg (fun _ _ => (v.1.1.hb _).1)]
    rfl
  rw [bonus,he,hs,ENNReal.toReal_natCast,ENNReal.toReal_ofReal
    (sum_nonneg fun _ _ => (v.1.1.hb _).1)]

theorem mobserved : Measurable (observed (c:=c) (W:=W) R) :=
  ((mopen R).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

theorem mtotal : Measurable (total (c:=c) (W:=W)) := by
  refine measurable_from_prod_countable_left fun i => ?_
  have he (a : Net c W) : total (a,i) =
      ∑' j, if a.Reach i j then ENNReal.ofReal (a.b j) else 0 := by
    refine (_root_.tsum_subtype {j | a.Reach i j} (fun j => ENNReal.ofReal (a.b j))).trans ?_
    exact tsum_congr fun j => by by_cases h : a.Reach i j <;> simp [h,Set.indicator]
  simp_rw [he]
  exact Measurable.tsum (fun j => Measurable.ite (mreach i j) (mb j).ennreal_ofReal measurable_const)

theorem mbonus : Measurable (bonus (c:=c) (W:=W)) :=
  mvolume.ennreal_toReal.inv.mul
    (measurable_const.add (measurable_const.mul mtotal.ennreal_toReal.neg.exp)).log

theorem mvertex : Measurable (vertex (c:=c) (W:=W) R) :=
  (meas_select (f:=fun v : Exp c W => v.1.1.b) (fun i => (mb i).comp measurable_fst.fst)
    measurable_fst.snd).add (mbonus.comp (mobserved R))

theorem mincident : Measurable (incident (c:=c) (W:=W) R) := by
  apply meas_select (f:=fun v : Exp c W => fun i =>
    ∑ j ∈ v.1.1.near i, reward (v.1.1.w i j) (probability R v.1.1 v.2 i j)) _ measurable_fst.snd
  intro i
  apply meas_sum ((mnear i).comp measurable_fst.fst)
  intro j
  have hm := (mprob (c:=c) (W:=W) R i j).comp
    (show Measurable (fun v : Exp c W => (v.1.1,v.2)) from measurable_fst.fst.prodMk measurable_snd)
  have ht : Measurable (fun v : Exp c W => v.1.1.w i j) := (mw i j).comp measurable_fst.fst
  unfold reward h negMulLog
  fun_prop

theorem incident_nonpos (v : Exp c W) : incident R v ≤ 0 := by
  refine sum_nonpos fun j _ => ?_
  rcases (v.1.1.hw v.1.2 j).1.eq_or_lt with he|hp
  · rw [prob_zero R _ _ _ _ he.symm,← he,reward_zero]
    simp
  exact reward_le (prob_unit R _ _ _ _) hp

theorem vertex_integrable (L : Law c W) (hc : 0 < c) : Integrable (vertex R) (experiment L) := by
  refine int_bound (mvertex R) (L:=W+log (1+c)) fun v => ?_
  have hn := remnant_bounds hc (x:=(total (observed R v)).toReal) ENNReal.toReal_nonneg
  have hb : (volume (observed R v)).toReal⁻¹ ≤ 1 := by
    by_cases he : volume (observed R v) = ∞
    · simp [he]
    have hv : Nonempty (Component R v) := ⟨⟨v.1.2,.refl⟩⟩
    have ht : 1 ≤ volume (observed R v) := by
      change 1 ≤ (ENat.card (Component R v) : ℝ≥0∞)
      exact_mod_cast (show 1 ≤ ENat.card (Component R v) from Order.one_le_iff_pos.mpr ENat.card_pos)
    exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono he ht)
  unfold remnant at hn
  rw [vertex,bonus,abs_of_nonneg (add_nonneg (v.1.1.hb _).1 (mul_nonneg
    (inv_nonneg.mpr ENNReal.toReal_nonneg) hn.1))]
  exact add_le_add (v.1.1.hb _).2 ((mul_le_of_le_one_left hn.1 hb).trans hn.2)

end Direct
end
end Bethe.Net.Bond

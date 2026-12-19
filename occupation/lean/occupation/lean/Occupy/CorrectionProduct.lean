module
public import Occupy.Correction

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {I J C : Type} {T U : Finset (I × J)} {e : I ≃ J} {f : I → C} {g : J → C}
variable [DecidableEq C] [Fintype I] [Fintype C]

def inflation (f : I → C) (T : Finset (I × J)) :=
  ∏ c, corr (pop f c) (useCount T f c)

def baseProb (f : I → C) (T : Finset (I × J)) :=
  ∏ p ∈ T, (pop f (f p.1):ℝ)⁻¹

omit [Fintype C] in
theorem base_nn (f : I → C) (T : Finset (I × J)) : 0 ≤ baseProb f T :=
  prod_nonneg fun _ _ => by positivity

theorem Valid.inflation_ge (h : Valid T f g) : 1 ≤ inflation f T :=
  one_le_prod₀ fun c _ => corr_ge (h.le c)

theorem Valid.inflation_pos (h : Valid T f g) : 0 < inflation f T :=
  zero_lt_one.trans_le h.inflation_ge

theorem Valid.inflation_exp (h : Valid T f g) : inflation f T ≤ exp T.card := by
  refine le_trans (b:=∏ c, exp (useCount T f c))
    (prod_le_prod₀ (fun c _ => zero_le_one.trans (corr_ge (h.le c)))
      (fun c _ => corr_exp (h.le c))) ?_
  rw [← exp_sum,← Nat.cast_sum,useCount_sum]

@[simp] theorem inflation_empty (f : I → C) :
    inflation f (∅ : Finset (I × J)) = 1 := by simp [inflation,useCount,corr]

theorem inflation_local {k m : ℕ} (ht : T.card ≤ k) (hm : k ≤ m)
    (hx : ∀ c, m ≤ pop f c) :
    inflation f T ≤ (corr m k)^(Fintype.card C) := by
  rw [← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun c _ => zero_le_one.trans (corr_ge
    ((useCount_le T f c).trans (ht.trans (hm.trans (hx c)))))) ?_
  exact fun c _ => (corr_anti ((useCount_le T f c).trans (ht.trans hm)) (hx c)).trans
    (corr_mono ((useCount_le T f c).trans ht) hm)

theorem base_fiber (f : I → C) (T : Finset (I × J)) :
    baseProb f T = ∏ c, ((pop f c:ℝ)^(useCount T f c))⁻¹ := by
  unfold baseProb
  rw [← prod_fiberwise T (fun p => f p.1)]
  refine prod_congr rfl fun c _ => ?_
  rw [← inv_pow, useCount,← prod_const]
  exact prod_congr rfl fun p hp => by rw [show f p.1 = c from (mem_filter.mp hp).2]

theorem Valid.mass [DecidableEq I] [DecidableEq J] [Fintype J] (h : Valid T f g)
    (h0 : ∀ c, pop f c = pop g c) (hp : ∀ c, 0 < pop f c) :
    ((extW f g T).card:ℝ) = (box f g).card * baseProb f T * inflation f T := by
  rw [← h.falling h0,base_fiber,inflation,Nat.cast_mul,Nat.cast_prod,mul_assoc,
     mul_assoc,← prod_mul_distrib,← prod_mul_distrib]
  suffices (∏ c, (↑((pop f c).descFactorial (useCount T f c)):ℝ) *
      (((pop f c:ℝ)^(useCount T f c))⁻¹ * corr (pop f c) (useCount T f c))) = 1 by
    rw [this,mul_one]
  refine prod_eq_one fun c _ => ?_
  have := hp c
  have := Nat.descFactorial_pos.mpr (h.le c)
  unfold corr
  field_simp
end
end Occupy

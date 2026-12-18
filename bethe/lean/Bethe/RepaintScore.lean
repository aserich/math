module
public import Bethe.Repaint

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {c W δ ε a L : ℝ} {d r s k i j : ℕ} {P A : Paint} {Q : Palette} {T : Tree}
    {x y : T.V × Ω} (R : Boost W δ)

theorem compare_int {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, f x ≤ g x + δ) : (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + δ := by
  have hh := integral_mono hf (hg.add (integrable_const δ)) h
  simp only [Pi.add_apply] at hh
  rw [integral_add hg (integrable_const _)] at hh
  simpa using hh

namespace Plan
variable (B : Plan) (F : T.Decision)

def agrees (B : Plan) (F : T.Decision) :=
  ∀ x, ∀ i ∈ T.ports x.1, F.p x i = B.prob T.random x i

theorem point_up (hW : T.Bounded W) (hd : T.Cap d) (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) W, A.mark (R.f t) = B.D.P.mark t) (ha : B.agrees F)
    (k : ℕ) (x : T.V × Ω) :
    F.returns c k x ≤ (B.repaint A).point (T.boost R).random c k x + (d+1:ℝ)*δ := by
  let C := B.repaint A
  have he (y : T.V × Ω) (i : ℕ) (hi : i ∈ T.ports y.1) :
      F.p y i = C.prob (T.boost R).random y i :=
    (ha y i hi).trans (B.prob_repaint R hW h y i).symm
  have hh := Tree.bonus_boost R hc hW hδ (D:=F.mask) (E:=C.mask (T.boost R).random)
    (fun y i hi => iff_of_eq (congrArg (T.toss y i ≤ ·) (he y i hi))) k x
  have hs : T.seeds.star F.pay x ≤ (T.boost R).seeds.star (C.pay (T.boost R).random) x + d*δ := by
    refine add_edge_error (T:=T.seeds) (g:=C.pay (T:=(T.boost R).seeds) (T.boost R).random) (d:=d) (fun u => hd u.1) hδ.le x ?_
    intro i hi
    have hu := R.close _ ⟨T.hw x.1 i,hW.2.2 x.1 i⟩
    change reward (T.w x.1 i) (F.p x i) ≤ reward (R.f (T.w x.1 i)) _ + _
    rw [← he x i hi]
    exact reward_up hδ.le (T.hw _ _) hu.1 hu.2.le (F.unit _ _) (F.zero _ _)
  have hb : T.b x.1 ≤ (T.boost R).seeds.b x := (R.close _ ⟨T.hb _,hW.2.1 _⟩).1
  change _ ≤ C.point _ _ _ _ + _
  unfold Tree.Decision.returns point
  linarith! only [hb,hh,hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hδ.le]

theorem point_down (hW : T.Bounded W) (hd : T.Cap d) (hc : 0 < c) (ha : 0 < a)
    (hδ : δ ≤ a) (hsq : δ ≤ a*a) (k : ℕ) (x : T.V × Ω) :
    B.point (T.boost R).random c k x ≤ ((B.back R).use T ha).returns c k x + (d+1:ℝ)*a := by
  let F := (B.back R).use T ha
  have he (y : T.V × Ω) (i : ℕ) :
      F.p y i = if T.w y.1 i < a then 0 else B.prob (T.boost R).random y i :=
    congrArg (fun p => if T.w y.1 i < a then 0 else p) (B.prob_back R hW y i)
  have hh := Tree.bonus_unboost R hc hW (D:=F.mask) (E:=B.mask (T.boost R).random)
    (fun y i _ h => by
      change T.toss y i ≤ F.p y i at h
      erw [he] at h
      split at h
      · exact h.trans (B.unit _).1
      exact h) k x
  have hs : (T.boost R).seeds.star (B.pay (T.boost R).random) x ≤ T.seeds.star F.pay x + d*a := by
    refine add_edge_error (T:=T.seeds) (f:=B.pay (T:=(T.boost R).seeds) (T.boost R).random) (d:=d) (fun u => hd u.1) ha.le x ?_
    intro i hi
    have hu := R.close _ ⟨T.hw x.1 i,hW.2.2 x.1 i⟩
    change reward (R.f (T.w x.1 i)) _ ≤ reward (T.w x.1 i) (F.p x i) + _
    rw [he]
    exact reward_down ha (T.hw _ _) hu.1 (hu.2.le.trans (add_le_add le_rfl hsq)) (R.good _) (B.unit _)
  have hb : (T.boost R).seeds.b x ≤ T.b x.1 + a :=
    (R.close _ ⟨T.hb _,hW.2.1 _⟩).2.le.trans (add_le_add le_rfl hδ)
  change _ ≤ F.returns _ _ _ + _
  unfold Tree.Decision.returns point
  linarith! only [hb,hh,hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) ha.le]

theorem point_int (h : T.Box Q d W L) (hc : 0 < c) (k : ℕ) :
    Integrable (B.point T.random c k) T.seeds.μ :=
  int_bound (B.point_meas T.random _ _) (B.point_bound T.random h.seeds hc k)

end Plan
end
end Bethe

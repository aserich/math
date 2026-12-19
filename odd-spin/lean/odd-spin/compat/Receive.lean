-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Attach

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}


lemma both_extension {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
    (L : ℕ) (T : KernelTower Ω (L+1)) (U : KernelTower Λ (L+1))
    (V : FinitePath Ω (L+1) → Spin) (hV : Both L T V) :
    Both L (KernelTower.prod _ T U) (fun w => V (pathFst _ w)) := by
  induction L with
  | zero =>
    have hh : ∃ a, 0 < U.1.weight a := by
      by_contra! h
      have hh := Finset.sum_nonpos (s := Finset.univ) (fun x _ => h x)
      rw [U.1.total] at hh
      norm_num at hh
    obtain ⟨a,ha⟩ := hh
    obtain ⟨⟨b,hb,hb'⟩,⟨c,hc,hc'⟩⟩ := hV
    exact ⟨⟨(b,a),mul_pos hb ha,hb'⟩,⟨(c,a),mul_pos hc ha,hc'⟩⟩
  | succ L ih =>
    intro x
    exact ih (T.2 x.1) (U.2 x.2) (fun y => V (x.1,y)) (hV x.1)

def unaryCost (S : State κ L N b p) (d : Draw κ N p) (F : Table κ p) (v : control L p)
    (w : FinitePath S.Ω (L+1)) (y : FinitePath (Aux v) (L+1)) :=
  if d.lit then pay v (F d.sign) (S.V d.site w) y else 0

def receive (S : State κ L N b p) (i : Cell N b) (F : Table κ p) (v : control L p) :
    State κ L N b p where
  Ω := S.Ω × Aux v
  T := KernelTower.prod _ S.T (hidden v)
  V j w := S.V j (pathFst _ w)
  H z w := S.H z (pathFst _ w) + unaryCost S (fetch z i) F v (pathFst _ w) (pathSnd _ w)
  sees j := both_extension L S.T (hidden v) (S.V j) (S.sees j)

def shown (S : State κ L N b p) (R : Rate p) (u : Kind L → ℝ) (t : Tail L N)
    (z : Supply κ N b p) (F : Table κ p) (v : control L p) (d : Draw κ N p) :=
  root (KernelTower.prod _ S.T (hidden v)) (fun j : Labels L (Site N) => prior j.1.1)
    (gridExponents L) (fun w => S.H z (pathFst _ w) +
      unaryCost S d F v (pathFst _ w) (pathSnd _ w)) (rootArray t.2.1 t.2.2)
    (fun j w => dictionaryFactor
      (fun l k x y => direction l ((S.frame R).spinAt k x) y)
      (fun l k x y => anchor l ((S.frame R).spinAt k x) y) u j (pathFst _ w))

lemma shown_eq (S : State κ L N b p) (R : Rate p) (u : Kind L → ℝ) (t : Tail L N)
    (z : Supply κ N b p) (F : Table κ p) (v : control L p) (d : Draw κ N p) :
    shown S R u t z F v d =
      if d.lit then newView (S.frame R) u v F t z d.sign d.site
      else view (S.frame R) u t (S.H z) := by
  by_cases h : d.lit
  · rw [ite_eq_left h]
    unfold shown unaryCost
    simp only [h,ite_true]
    rfl
  · rw [ite_eq_right h]
    let g := dictionaryFactor
      (fun l k x y => direction l (S.V k x) y)
      (fun l k x y => anchor l (S.V k x) y) u
    have he := expand_right (rootArray t.2.1 t.2.2) _ S.T (hidden v)
      (fun j : Labels L (Site N) => prior j.1.1) (gridExponents L)
      (S.H z) g (fun _ _ => 0)
    rw [backwardLog_const _ _ _ (fun j => (gridExponents_pos L j).ne'),sub_eq_zero] at he
    unfold shown unaryCost
    simp only [h]
    exact he

lemma receive_block (S : State κ L N b p) (R : Rate p) (i : Cell N b) (hi : Vacant S i)
    (F : Table κ p) (v : control L p) (u : Kind L → ℝ) (t : Tail L N) :
    block ((receive S i F v).frame R) u t - block (S.frame R) u t =
    R.u * (iid N b (drawLaw R N)).expect (unaryGain (S.frame R) u v F t) := by
  let G := fun z d => shown S R u t z F v d
  have hg (z d e) : G (refill z i d) e = G z e := by unfold G shown; rw [hi]
  change (iid N b (drawLaw R N)).expect (fun z => G z (fetch z i)) -
    (iid N b (drawLaw R N)).expect (fun z => view (S.frame R) u t (S.H z)) = _
  rw [fresh _ i G hg,← FiniteLaw.expect_sub,← FiniteLaw.expect_mul_left]
  apply FiniteLaw.expect_congr
  intro z
  rw [show G z = _ from funext (shown_eq S R u t z F v)]
  exact lit_mean R (newView (S.frame R) u v F t z) (view (S.frame R) u t (S.H z))

theorem receive_avg (S : State κ L N b p) (R : Rate p) (i : Cell N b) (hi : Vacant S i)
    (F : Table κ p) (v : control L p) (u : Kind L → ℝ) :
    avg ((receive S i F v).frame R) u - avg (S.frame R) u =
    R.u * stepAvg (S.frame R) (unaryGain (S.frame R) u v F) := by
  unfold avg stepAvg
  rw [← integral_sub (block_integrable _ _) (block_integrable _ _),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (receive_block S R i hi F v u))

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

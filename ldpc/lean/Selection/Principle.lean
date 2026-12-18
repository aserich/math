module
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

/-! A compact ascent principle with no probability assumptions. -/
@[expose] public section
namespace Selection
open Finset
noncomputable section

variable {X : Type*} [TopologicalSpace X] {R : X → X → Prop}
  {B : X → X} {J F H : X → ℝ} {D : X → X → ℝ} {x y : X}

/-- A closed order with enough continuous increasing tests to distinguish
    ordered pairs. Reflexivity and transitivity are not needed. -/
structure TestOrder (R : X → X → Prop) : Prop where
  closed : IsClosed {z : X × X | R z.1 z.2}
  separate : ∀ {x y}, R x y → x ≠ y →
    ∃ f : X → ℝ, Continuous f ∧ (∀ {u v}, R u v → f u ≤ f v) ∧ f x < f y

theorem TestOrder.reverse (o : TestOrder R) : TestOrder (fun x y => R y x) := by
  refine ⟨o.closed.preimage (continuous_snd.prodMk continuous_fst),?_⟩
  intro x y h e
  obtain ⟨f,hf,hm,hl⟩ := o.separate h (Ne.symm e)
  exact ⟨fun z => -f z,hf.neg,fun h => neg_le_neg (hm h),neg_lt_neg hl⟩

theorem TestOrder.pi {I : Type*} (o : TestOrder R) :
    TestOrder (fun x y : I → X => ∀ i, R (x i) (y i)) := by
  constructor
  · simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have hc : Continuous fun z : (I → X) × (I → X) => (z.1 i,z.2 i) :=
      ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
    exact o.closed.preimage hc
  intro x y h e
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext e)
  obtain ⟨f,hf,hm,hl⟩ := o.separate (h i) hi
  exact ⟨fun z => f (z i),hf.comp (continuous_apply i),fun h => hm (h i),hl⟩

variable [CompactSpace X]

/-- Every finite list of tests stops improving at a maximizer of their
    sum. Compactness gives a point where all tests stop improving at once. -/
theorem TestOrder.improve (o : TestOrder R) (hc : Continuous B) (hj : Continuous J)
    (mono : ∀ {u v}, R u v → R (B u) (B v))
    (up : ∀ u, R u (B u) → J u ≤ J (B u)) (hx : R x (B x)) :
    ∃ z, B z = z ∧ J x ≤ J z := by
  let K := {z | R z (B z)} ∩ {z | J x ≤ J z}
  have hk : IsCompact K :=
    ((o.closed.preimage (continuous_id.prodMk hc)).inter
      (isClosed_le (continuous_const (y := J x)) hj)).isCompact
  have hn : K.Nonempty := ⟨x,hx,le_refl (J x)⟩
  have stable (z) (hz : z ∈ K) : B z ∈ K := ⟨mono hz.1,hz.2.trans (up z hz.1)⟩
  let T := {f : X → ℝ // Continuous f ∧ ∀ {u v}, R u v → f u ≤ f v}
  let Z (f : T) := {z | f.val z = f.val (B z)}
  have hz (f : T) : IsClosed (Z f) := isClosed_eq f.property.1 (f.property.1.comp hc)
  have he (s : Finset T) : (K ∩ ⋂ f ∈ s, Z f).Nonempty := by
    have hg : Continuous fun z => ∑ f ∈ s, f.val z := continuous_finsetSum _ fun f _ => f.property.1
    obtain ⟨z,hkz,hm⟩ := hk.exists_isMaxOn hn hg.continuousOn
    refine ⟨z,hkz,Set.mem_iInter₂.mpr fun f hf => ?_⟩
    change f.val z = f.val (B z)
    by_contra h
    exact (sum_lt_sum (s := s) (f := fun g => g.val z) (g := fun g => g.val (B z))
      (fun g _ => g.property.2 hkz.1)
      ⟨f,hf,lt_of_le_of_ne (f.property.2 hkz.1) h⟩).not_ge (hm (stable z hkz))
  obtain ⟨z,hkz,heq⟩ := hk.inter_iInter_nonempty Z hz he
  refine ⟨z,?_,hkz.2⟩
  by_contra h
  obtain ⟨f,hf,hm,hl⟩ := o.separate hkz.1 (Ne.symm h)
  exact hl.ne (Set.mem_iInter.mp heq ⟨f,hf,hm⟩)

theorem TestOrder.stationary (o : TestOrder R) (hc : Continuous B) (hj : Continuous J)
    (mono : ∀ {u v}, R u v → R (B u) (B v))
    (up : ∀ u, R u (B u) ∨ R (B u) u → J u ≤ J (B u))
    (hx : R x (B x) ∨ R (B x) x) :
    ∃ z, B z = z ∧ J x ≤ J z :=
  hx.elim (o.improve hc hj mono (fun u h => up u (.inl h)))
    (o.reverse.improve hc hj (fun h => mono h) (fun u h => up u (.inr h)))


/-- The diagonal pairing is the incidence correction. H and D include
    any intensity or type weights. No common arity is assumed. -/
structure Bethe (R : X → X → Prop) (B : X → X) (J F H : X → ℝ)
    (D : X → X → ℝ) : Prop where
  identity : ∀ x, J x = F x + H x - D x x
  factor : ∀ {x y}, R x y ∨ R y x → D x y - D x x ≤ H y - H x
  site : ∀ {x y}, R x y ∨ R y x → D y (B x) - D x (B x) ≤ F y - F x

namespace Bethe

omit [TopologicalSpace X] [CompactSpace X] in
/-- Each of the two tangent errors is nonnegative, and their sum is
    exactly the change in the objective. -/
theorem split (l : Bethe R B J F H D) (he : y = B x) (h : R x y ∨ R y x) :
    let a := H y - H x - (D x y - D x x)
    let b := F y - F x - (D y y - D x y)
    0 ≤ a ∧ 0 ≤ b ∧ J y - J x = a+b := by
  have hh := l.site h
  rw [← he] at hh
  exact ⟨sub_nonneg.mpr (l.factor h),sub_nonneg.mpr hh,by rw [l.identity,l.identity];linarith⟩

omit [TopologicalSpace X] [CompactSpace X] in
theorem step (l : Bethe R B J F H D) (he : y = B x) (h : R x y ∨ R y x) :
    J x ≤ J y := by
  obtain ⟨ha,hb,hj⟩ := l.split he h
  exact sub_nonneg.mp ((add_nonneg ha hb).trans_eq hj.symm)

theorem ascend (l : Bethe R B J F H D) (o : TestOrder R)
    (hc : Continuous B) (hj : Continuous J)
    (mono : ∀ {u v}, R u v → R (B u) (B v))
    (hx : R x (B x) ∨ R (B x) x) :
    ∃ z, B z = z ∧ J x ≤ J z :=
  o.stationary hc hj mono (fun _ => l.step rfl) hx

end Bethe

end
end Selection

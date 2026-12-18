module
public import Bethe.SoficLimit

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology
open scoped Classical
open Bethe.Tree MeasureTheory
variable {T : Tree} {r d : ℕ} {P : Paint} {δ : ℝ}
structure Tags (T : Tree) where
  key : T.V → ℕ
  meas : Measurable key
  small : (Set.range key).Finite

namespace Tags
variable (A : Tags T) (P : Paint)

def code (v : T.V) := number (P.mark (T.b v),A.key v)

def tagged : Tree := { T with
  b := fun v => (A.code P v:ℝ)
  w := fun v i => (P.mark (T.w v i):ℝ)
  mb := meas_discrete (fun n : ℕ => (n:ℝ)) (meas_discrete number ((P.meas.comp T.mb).prodMk A.meas))
  mw := fun i => meas_discrete (fun n : ℕ => (n:ℝ)) (P.meas.comp (T.mw i))
  hb := fun _ => Nat.cast_nonneg _
  hw := fun _ _ => Nat.cast_nonneg _
  same := fun v i hi => by rw [T.same v i hi] }

theorem palette : ∃ Q : Paint,
    (∀ v : T.V, Q.mark ((A.tagged P).b v) = A.code P v) ∧
    ∀ (v : T.V) i, Q.mark ((A.tagged P).w v i) = P.mark (T.w v i) := by
  have hf : (Set.range (A.code P)).Finite :=
    ((P.small.prod A.small).image number).subset (by
      rintro _ ⟨v,rfl⟩
      exact ⟨_,⟨Set.mem_range_self _,Set.mem_range_self _⟩,rfl⟩)
  obtain ⟨N,hN⟩ := (hf.union P.small).bddAbove
  let Q : Paint := ⟨fun x => min N ⌊x⌋₊,measurable_const.min measurable_id.nat_floor,
    (Set.finite_Iic N).subset (by rintro _ ⟨x,rfl⟩;exact min_le_left N ⌊x⌋₊)⟩
  refine ⟨Q,fun v => ?_,fun v i => ?_⟩
  · change min N ⌊(A.code P v:ℝ)⌋₊ = _
    rw [Nat.floor_natCast,min_eq_right (hN (Or.inl (Set.mem_range_self _)))]
  · change min N ⌊(P.mark (T.w v i):ℝ)⌋₊ = _
    rw [Nat.floor_natCast,min_eq_right (hN (Or.inr (Set.mem_range_self _)))]

variable {Q : Paint}
theorem project (h₁ : ∀ v : T.V, Q.mark ((A.tagged P).b v) = A.code P v)
    (h₂ : ∀ (v : T.V) i, Q.mark ((A.tagged P).w v i) = P.mark (T.w v i))
    {x y : T.V} (he : (A.tagged P).code Q r x = (A.tagged P).code Q r y) :
    T.code P r x = T.code P r y ∧ A.key x = A.key y := by
  induction r generalizing x y with
  | zero =>
    obtain ⟨h,h'⟩ := code_base he
    rw [h₁,h₁] at h
    obtain ⟨ha,hb⟩ := Prod.mk.inj (number_inj h)
    exact ⟨congrArg number (Prod.ext ha h'),hb⟩
  | succ r ih =>
    obtain ⟨h,e,hh⟩ := code_step.mp he
    refine ⟨code_intro (ih h).1 e (fun i => ?_) (fun i => (ih (hh i).2).1),(ih h).2⟩
    exact (h₂ _ _).symm.trans ((hh i).1.trans (h₂ _ _))

theorem sample (hd : T.Cap d) (r : ℕ) (hδ : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (v : J → T.V)
      (e : Equiv.Perm (T.Stub v)), T.Models P (r+1) δ v ∧ Paired P r v e ∧
      (∀ z, A.key (v (e z).1) = A.key (T.move (v z.1) z.2.val)) ∧
      ∀ f : T.V → ℝ, (∀ x y, A.key x = A.key y → f x = f y) → (∀ x, |f x| ≤ 1) →
        |(∑ j, f (v j)) / (Fintype.card J:ℝ) - ∫ x, f x ∂T.μ| < δ := by
  obtain ⟨Q,h₁,h₂⟩ := A.palette P
  have hD : (A.tagged P).Cap d := hd
  obtain ⟨J,fi,ne,v,h⟩ := Tree.sample Q (r+1) hD hδ
  obtain ⟨e,he⟩ := h.pair hD.finite
  have hr := @project T (r+1) A P Q h₁ h₂
  refine ⟨J,fi,ne,v,e,⟨fun f g hf hg => h.1 f g (fun x y s => hf x y (hr s).1)
    (fun x y s => hg x y (hr s).1),fun f hf => h.2 f (fun x y s => hf x y (hr s).1)⟩,
    fun z => ?_,fun z => ?_,fun f hf => h.2 f (fun x y s => hf x y (hr s).2)⟩
  · obtain ⟨a,b⟩ := Prod.mk.inj (he z)
    obtain ⟨b,c⟩ := Prod.mk.inj b
    exact Prod.ext (A.project P h₁ h₂ a).1
      (Prod.ext ((h₂ _ _).symm.trans (b.trans (h₂ _ _))) (A.project P h₁ h₂ c).1)
  exact (A.project P h₁ h₂ (Prod.mk.inj (he z)).1).2
end Tags
end
end Bethe.PaletteCount

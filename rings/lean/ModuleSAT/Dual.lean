module
public import ModuleSAT.Statement
public import Mathlib.GroupTheory.FiniteAbelian.Duality

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F]
  {N : ℕ} [NeZero N]

theorem enough_roots (N : ℕ) [NeZero N] :
    HasEnoughRootsOfUnity (Multiplicative (ZMod N)) N where
  prim := ⟨.ofAdd 1,IsPrimitiveRoot.iff_orderOf.mpr
    ((orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one N))⟩
  cyc := by
    let A := Multiplicative (ZMod N)
    let e : A ≃* Aˣ := toUnits
    have : IsCyclic Aˣ := isCyclic_of_injective e.symm.toMonoidHom e.symm.injective
    exact isCyclic_of_injective (rootsOfUnity N A).subtype Subtype.val_injective

omit [Finite G] in
theorem sufficient (hN : ∀ x : G, N • x = 0) :
    HasEnoughRootsOfUnity (Multiplicative (ZMod N)) (Monoid.exponent (Multiplicative G)) := by
  have := enough_roots N
  exact HasEnoughRootsOfUnity.of_dvd _ (n := N)
    (Monoid.exponent_dvd_of_forall_pow_eq_one (fun g => hN g.toAdd))

theorem dual_size (hN : ∀ x : G, N • x = 0) :
    Nat.card (G →+ ZMod N) = Nat.card G := by
  have := sufficient hN
  let e : Multiplicative (ZMod N) ≃* (Multiplicative (ZMod N))ˣ := toUnits
  exact (Nat.card_congr (AddMonoidHom.toMultiplicative.trans
    e.monoidHomCongrRight.toEquiv)).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) _)

theorem separate (hN : ∀ x : G, N • x = 0) {L : AddSubgroup G} {x : G} (hx : x ∉ L) :
    ∃ χ : G →+ ZMod N, (∀ y ∈ L, χ y = 0) ∧ χ x ≠ 0 := by
  have := sufficient hN
  have hh := mt (CommGroup.forall_monoidHom_apply_eq_one_iff (Multiplicative (ZMod N))
    (AddSubgroup.toSubgroup L) (.ofAdd x)).mp hx
  push Not at hh
  obtain ⟨φ,hφ,hx⟩ := hh
  let e : Multiplicative (ZMod N) ≃* (Multiplicative (ZMod N))ˣ := toUnits
  let χ := AddMonoidHom.toMultiplicative.symm (e.symm.toMonoidHom.comp φ)
  refine ⟨χ,fun y hy => ?_,fun he => hx ?_⟩
  · change e.symm (φ (.ofAdd y)) = 1
    rw [hφ (.ofAdd y) hy,map_one]
  exact e.symm.map_eq_one_iff.mp he

omit [NeZero N] in
theorem zmod_period (x : ZMod N) : N • x = 0 := by simp [nsmul_eq_mul]

omit [Finite G] [NeZero N] in
theorem character_period (d : G →+ ZMod N) : N • d = 0 :=
  AddMonoidHom.ext fun x => (AddMonoidHom.nsmul_apply _ _ x).trans (zmod_period _)

theorem eval_surj (hN : ∀ x : G, N • x = 0) :
    Function.Surjective (AddMonoidHom.eval : G →+ (G →+ ZMod N) →+ ZMod N) := by
  have hi : Function.Injective (AddMonoidHom.eval : G →+ (G →+ ZMod N) →+ ZMod N) := by
    intro x y he
    by_contra hn
    obtain ⟨χ,_,hx⟩ := separate hN (L := ⊥) (x := x-y) (by simp [sub_ne_zero.mpr hn])
    apply hx
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun he χ)
  let : Fintype G := Fintype.ofFinite G
  apply (Fintype.bijective_iff_injective_and_card _).mpr _ |>.2
  refine ⟨hi,?_⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,dual_size character_period,
    dual_size hN]

end
end ModuleSAT


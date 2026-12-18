module
public import OnePool.Moving
public import Profiles.Statement

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

open Profiles
variable {A R : Type} {V : A → ℕ} {K : R → ℕ}

def listing {k m : ℕ} (f : Fin k → Fin m) (q : Fin m → Slots Unit)
    (h : ∀ i, (atCheck f i).card = (q i).degree) :
    Names q (fun _ : Fin k => ()) :=
  ⟨(Equiv.sigmaCongrRight (β₁:=fun i => Fin (q i).degree)
      (β₂:=fun i => {z // f z = i}) (fun i => Fintype.equivOfCardEq
        (by rw [Fintype.card_fin,Fintype.card_subtype]; exact (h i).symm))).trans
      (Equiv.sigmaFiberEquiv f),fun _ => rfl⟩

theorem listing_owner {k m : ℕ} (f : Fin k → Fin m) (q : Fin m → Slots Unit)
    (h : ∀ i, (atCheck f i).card = (q i).degree) : (listing f q h).owner = f := rfl

def parity (n : ℕ) : Profiles.Check Unit Bool 2 :=
  ⟨⟨n, fun _ => ()⟩,⟨hard univ,_,hard_block _⟩,hard_block _⟩

def bitType (V : A → ℕ) {L : A → Rate Bool} (h : ∀ a, Block (L a) 2)
    (a : A) : Owner Unit Bool 2 := ⟨⟨V a, fun _ => ()⟩,fair,⟨L a,_,h a⟩,h a⟩

namespace Lists
variable (D : Lists V K) {L : A → Rate Bool} (h : ∀ a, Block (L a) 2)

abbrev packet : Packet Unit Bool 2 where
  d := D.d
  m := D.m
  k := D.k
  a := bitType V h ∘ D.a
  r := parity ∘ K ∘ D.r
  t := fun _ => ()
  wiring := ⟨listing D.v _ D.vl,listing D.w _ D.wl⟩

theorem signs (i : Fin D.m) (z : Fin D.k → Bool) :
    wordSign univ (z ∘ (D.packet h).ask i) = wordSign (atCheck D.w i) z := by
  let B := D.packet h
  have he : B.P.check = D.w := rfl
  change (∏ j, bit (z (B.ask i j))) = ∏ j ∈ atCheck D.w i, bit (z j)
  refine prod_bij (fun j _ => B.ask i j) (fun j _ => check_mem.mpr ?_) ?_ ?_ (fun _ _ => rfl)
  · rw [← he]; exact B.check_at i j
  · intro j _ l _ h'
    have h'' : (⟨i,j⟩ : Pins (Check.toSlots ∘ B.r)) = ⟨i,l⟩ :=
      B.wiring.rows.number.injective h'
    exact eq_of_heq (Sigma.mk.inj h'').2
  · intro j hj
    have e : B.P.check j = i := he.symm ▸ check_mem.mp hj
    subst i
    exact ⟨(B.wiring.rows.number.symm j).2,mem_univ _,B.wiring.rows.number.apply_symm_apply _⟩

theorem profile_eq : (D.packet h).P = D.profile L := by
  have he (i : Fin D.m) : (D.packet h).P.fac i = hard (atCheck D.w i) := by
    apply funext
    intro (g : (Config Bool D.k → ℝ) → ℝ)
    change hard (univ : Finset (Fin (K (D.r i))))
      (fun z => g (fun x => z (x ∘ (D.packet h).ask i))) = _
    refine (hard_apply _ _).trans (Eq.trans ?_ (hard_apply (atCheck D.w i) g).symm)
    refine fair.eq fun b => congrArg g (funext fun z => ?_)
    exact congrArg (fun t => 1 + bit b * t) (D.signs h i z)
  unfold profile typed
  exact congrArg (fun v => (⟨fun _ => fair, L ∘ D.a,D.v,D.w,v,fun _ => ()⟩ :
    Profile Bool Unit D.d D.m D.k)) (funext he)
end Lists
end Codes.Density

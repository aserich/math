module
public import ModuleSAT.Peel

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}

def oneAxis {E : Type} [DecidableEq E] (e : E) : F →+ (E → F) where
  toFun x := Pi.single e x
  map_zero' := Pi.single_zero (M := fun _ => F) e
  map_add' := Pi.single_add (f := fun _ => F) e

omit [Fintype G] in
/-- Dual certificate restricted to S. The first equation is an identity
    in the variables. The second says its target is inconsistent. -/
theorem certificate (hN : ∀ b : F, N • b = 0) (hn : ¬solvable B S) :
    ∃ ξ : Fin m → F →+ ZMod N,
      (∀ x, ∑ r ∈ S, ξ r (lin (B r).1 x) = 0) ∧ (∑ r ∈ S, ξ r (B r).2) ≠ 0 := by
  let L : (Fin n → G) →+ (S → F) := AddMonoidHom.pi fun r => lin (B r).1
  let b : S → F := fun r => (B r).2
  have hb : b ∉ L.range := by
    intro h
    obtain ⟨x,hx⟩ := AddMonoidHom.mem_range.mp h
    exact hn ⟨x,fun r hr => congrFun hx ⟨r,hr⟩⟩
  have hh (u : S → F) : N • u = 0 := funext fun _ => hN _
  obtain ⟨φ,hφ,hb⟩ := separate hh hb
  let ξ (r : Fin m) : F →+ ZMod N :=
    if hr : r ∈ S then φ.comp (oneAxis (⟨r,hr⟩ : S)) else 0
  have he (f : Fin m → F) : ∑ r ∈ S, ξ r (f r) = φ (fun i => f i) := by
    rw [← sum_coe_sort,← single_sum (fun i : S => f i),map_sum]
    exact sum_congr rfl fun r _ => by rw [show ξ r = _ from dite_eq_left r.property];rfl
  refine ⟨ξ,fun x => (he _).trans (hφ (L x) (AddMonoidHom.mem_range.mpr ⟨_,rfl⟩)),?_⟩
  rw [he]
  exact hb

def balanced (B : Instance G F k n m) (S : Finset (Fin m))
    (ξ : Fin m → F →+ ZMod N) (D : Fin n → G →+ ZMod N) :=
  ∀ x : Fin n → G, (∑ v, D v (x v)) + ∑ r ∈ S, ξ r (lin (B r).1 x) = 0

section
omit [NeZero N] [Fintype F] [Fintype G]

theorem leaf_balance {ξ : Fin m → F →+ ZMod N} {U : Fin n → G →+ ZMod N}
    (hi : Function.Injective (slots B r)) (hr : r ∈ S) (ht : terminal B S r i)
    (he : balanced B S ξ U) (j : Fin k) (hj : j ≠ i) :
    U (slots B r j) + (ξ r).comp ((B r).1.1 j) = 0 := by
  ext x
  let v := slots B r j
  let w : Fin n → G := Pi.single v x
  have hw : w v = x := Pi.single_eq_same _ _
  have hx {t} (ht : t ≠ v) : w t = 0 := Pi.single_eq_of_ne ht _
  have hh := he w
  rw [Fintype.sum_eq_single v (fun t h => by rw [hx h,map_zero]),hw,
    sum_eq_single_of_mem r hr] at hh
  · have h : lin (B r).1 w = (B r).1.1 j x := by
      change ∑ l, (B r).1.1 l (w (slots B r l)) = _
      rw [Fintype.sum_eq_single j,hw]
      intro l hl
      rw [hx (fun hl' => hl (hi hl')),map_zero]
    rw [h] at hh
    exact hh
  intro f hf hfr
  have h : lin (B f).1 w = 0 := by
    change ∑ l, (B f).1.1 l (w (slots B f l)) = 0
    exact sum_eq_zero fun l _ => by
      rw [hx (fun h => ht j hj (mem_verts.mpr ⟨f,mem_erase.mpr ⟨hfr,hf⟩,l,h⟩)),map_zero]
  rw [h,map_zero]

end

end
end ModuleSAT


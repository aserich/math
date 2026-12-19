module
public import ModuleSAT.TwoSampling
public import ModuleSAT.TwoRing
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section
namespace ModuleSAT.TwoForm
open Finset
noncomputable section

variable {F : Type} [Field F] [Fintype F] {Q : Dist (AlgebraXY F)} {p : ℕ}
  [Fact p.Prime] [CharP F p] {χ : F →+ ZMod p} {ρ : ℝ} {k n m : ℕ}

def both (Q : Dist (AlgebraXY F)) := ∀ w, 0 < Q w ↔ w = 0 ∨ w = X F * Y F
def reduced (χ : F →+ ZMod p) (w : AlgebraXY F) := χ (readXY F w)

omit [Fintype F] [CharP F p] in
theorem reduced_zero (χ : F →+ ZMod p) : reduced χ 0 = 0 := by simp [reduced]

omit [Fintype F] [CharP F p] in
theorem reduced_one (h : χ 1 = 1) : reduced χ (X F * Y F) = 1 := by
  rw [← xy_one,reduced,read_xy,h]

omit [CharP F p] in
theorem reduced_varied (hQ : both Q) (h : χ 1 = 1) : varied (Q.image (reduced χ)) :=
  ⟨0,1,image_pos.mpr ⟨0,(hQ _).mpr (.inl rfl),reduced_zero χ⟩,
    image_pos.mpr ⟨_,(hQ _).mpr (.inr rfl),reduced_one h⟩,zero_ne_one⟩

omit [Fintype F] in
theorem XY_equiv (h : χ 1 = 1) (Z : Config (Config Bool k × Config (Fin n) k) m)
    (b : Config (AlgebraXY F) m) (hb : ∀ i, b i = 0 ∨ b i = X F * Y F) :
    (∃ x : Fin n → AlgebraXY F, ∀ e,
      ∑ i, coefficient F ((Z e).1 i) * x ((Z e).2 i) = b e) ↔
    (∃ x : Fin n → ZMod p × ZMod p, ∀ e,
      ∑ i, pr (ZMod p) ((Z e).1 i) (x ((Z e).2 i)) = reduced χ (b e)) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun j => (χ (input (x j)).1,χ (input (x j)).2),fun e => ?_⟩
    rw [reduced,← hx e,map_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [xy_readout]
    cases (Z e).1 i <;> rfl
  rintro ⟨x,hx⟩
  let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  refine ⟨fun j => embedInput (f (x j).1,f (x j).2),fun e => ?_⟩
  calc
    _ = xy F (f (∑ i, pr (ZMod p) ((Z e).1 i) (x ((Z e).2 i)))) := by
      rw [map_sum,map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [xy_realize]
      cases (Z e).1 i <;> rfl
    _ = b e := by
      rw [hx e]
      rcases hb e with he|he
      · rw [he,reduced_zero,map_zero,map_zero]
      rw [he,reduced_one h,map_one,xy_one]

theorem probability_reduction (hr : ρ ∈ Set.Icc (0:ℝ) 1) (hQ : both Q)
    (h : χ 1 = 1) (k n : ℕ) [NeZero n] (m : ℕ) :
    FiniteRing.probability ((toss hr).image (coefficient F)) Q k n m =
      satProb (pair (ZMod p) hr) (Q.image (reduced χ)) k n m := by
  have he : Q = Q.image id := Dist.ext_E fun g => (Dist.image_E Q id g).symm
  rw [FiniteRing.probability_eq,Statement.probability_eq,FiniteRing.maps,Dist.comp,
      pair,coin_sample,he]
  conv_rhs => rw [← he]
  rw [coin_sample]
  apply Dist.eq
  intro Z
  apply eq_on_pos
  intro b hb
  exact congrArg mask (propext (XY_equiv h Z b fun e => (hQ _).mp (iid_positive.mp hb e)))

end
end ModuleSAT.TwoForm

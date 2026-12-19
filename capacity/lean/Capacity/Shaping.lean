module

public import Capacity.Quota
public import Capacity.Inactive

/-! A choice of the binary layout and separate deterministic maps.
Selection of the graph will be independent of these maps. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace MAC

structure Shape {ι : Type} (X : ι → Type) where
  B : ℕ
  hB : 0 < B
  P : Layout ι
  map : ∀ i,P.Words i → Track X (Fin B) i

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]

namespace Shape
variable (U : Shape X) (R : ι → ℝ)
instance : NeZero U.B := ⟨U.hB.ne'⟩
def joint (W : Ch (Input X)) :=
  U.P.augment (U.P.shaped (block W (Fin U.B)) U.map) (active R)

def fits := ∀ i,(U.B:ℝ)*R i + 1 ≤ U.P.k i
def thin := ∀ i,(U.P.k i:ℝ) ≤ U.B*(positive R i + 2)
def works (D : Design X) (ρ : ℝ) :=
  ∀ W : Ch (Input X), D.Interior W R ρ → U.P.Meets (U.joint R W) 10
end Shape

variable [Nonempty ι] (D : Design X) (R : ι → ℝ)

theorem choose_shape {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) (hd : 11 ≤ d)
    (hg : Degree X (positive R) d) :
    ∃ U : Shape X, U.P.d = d ∧ (∀ i,U.P.k i = ⌊(U.B:ℝ)*positive R i⌋₊+2) ∧
      U.thin R ∧ U.fits R ∧ U.works R D ρ := by
  obtain ⟨h,hh⟩ := allowance (positive R) (positive_pos R) hρ
  obtain ⟨B,hB,hB'⟩ := large_nat ((2*(Fintype.card ι:ℝ)+10)/(ρ/2))
    (1+h+(h+1)*Fintype.card D.J)
  have hBp : 0 < B := by omega
  have : NeZero B := ⟨hBp.ne'⟩
  have hmargin := (div_le_iff₀ (by positivity : 0 < ρ/2)).mp hB'
  have hd' : 0 < d := by omega
  let P := quota (positive R) B d hd'
  obtain ⟨p,hp⟩ := D.schedule (h:=h) (B:=B) (by omega)
  obtain ⟨f,hf⟩ := attainable_shape P (independent p) (h:=h)
    (labels_enough (positive R) hd' hg (by omega))
  let U : Shape X := ⟨B,hBp,P,f⟩
  refine ⟨U,rfl,fun _ ↦ rfl,?_,?_,?_⟩
  · intro i
    change ((⌊(B:ℝ)*positive R i⌋₊+2:ℕ):ℝ) ≤ (B:ℝ)*(positive R i+2)
    push_cast
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hBp
    linarith only [hb,Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (positive_pos R i).le)]
  · intro i
    have hu : R i ≤ positive R i := by
      unfold positive
      split <;> linarith
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) B))
      (1:ℝ)).trans (quota_low (positive R) B d hd' i)
  intro W hw
  apply P.inactive _ _ hd
  intro S hs ha
  have ht := quota_high (positive R) (positive_pos R) B d hd' hmargin S
  have he := hh S
  rw [total_active R S ha] at he ht
  have hx : (B:ℝ)*(total R S+ρ/2) ≤ share h ^ Fintype.card ι *
      cut (block W (Fin B)) (independent p) S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp W S)
      (pow_nonneg (share_range h).1 (Fintype.card ι)))
    have hh' := he.trans (mul_le_mul_of_nonneg_left (hw S hs ha)
      (pow_nonneg (share_range h).1 (Fintype.card ι+1)))
    refine (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α:=ℝ) B)).trans_eq ?_
    rw [pow_succ];ring
  rw [Layout.slack,le_sub_iff_add_le,add_comm]
  exact ht.trans (hx.trans (hf (block W (Fin B)) S))

end MAC
end
end Capacity


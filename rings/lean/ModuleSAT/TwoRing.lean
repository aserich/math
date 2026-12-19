module
public import ModuleSAT.TwoPotential
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section
namespace ModuleSAT.TwoForm
open TrivSqZeroExt
noncomputable section

/-- Dual numbers in X over dual numbers in Y, with basis 1, Y, X, XY. -/
abbrev AlgebraXY (F : Type) := DualNumber (DualNumber F)
instance (F : Type) [Fintype F] : Fintype (AlgebraXY F) :=
  inferInstanceAs (Fintype ((F × F) × (F × F)))

variable {F : Type} [Field F]

def X (F : Type) [Field F] : AlgebraXY F := inr 1
def Y (F : Type) [Field F] : AlgebraXY F := inl (inr 1)
def coefficient (F : Type) [Field F] (b : Bool) : AlgebraXY F :=
  if b then Y F else X F
def xy (F : Type) [Field F] : F →+ AlgebraXY F where
  toFun t := inr (inr t)
  map_zero' := rfl
  map_add' _ _ := by simp only [inr_add]
def readXY (F : Type) [Field F] : AlgebraXY F →+ F where
  toFun w := snd (snd w)
  map_zero' := rfl
  map_add' _ _ := rfl
def input (w : AlgebraXY F) : F × F := (snd (fst w),fst (snd w))
def embedInput (u : F × F) : AlgebraXY F := inl (inr u.1) + inr (inl u.2)

theorem read_xy (a : F) : readXY F (xy F a) = a := rfl
theorem xy_one : xy F 1 = X F * Y F := by
  apply TrivSqZeroExt.ext
  · simp [X,Y,xy]
  · change (inr 1 : DualNumber F) = _
    simp only [snd_inr,DualNumber.snd_mul,
      X,Y,fst_inr,snd_inl,zero_mul,zero_add,one_mul,fst_inl]

theorem square_zero : X F ^ 2 = 0 ∧ Y F ^ 2 = 0 := by
  simp only [X,Y,pow_two,inr_mul_inr,inl_mul_inl,inl_zero,and_self]

theorem xy_readout (b : Bool) (x : AlgebraXY F) :
    readXY F (coefficient F b * x) = pr F b (input x) := by
  change snd (snd (_ * x)) = _
  cases b <;> simp only [coefficient,pr,X,Y,input,DualNumber.snd_mul,
    snd_inr,fst_inr,fst_inl,snd_inl,zero_mul,zero_add,add_zero,one_mul,
    ↓reduceIte,Bool.false_eq_true] <;> rfl

theorem xy_realize (b : Bool) (u : F × F) :
    coefficient F b * embedInput u = xy F (pr F b u) := by
  change _ = inr (inr _)
  cases b <;> apply TrivSqZeroExt.ext <;> simp only [embedInput,coefficient,pr,X,Y,
    fst_mul,DualNumber.snd_mul,fst_add,snd_add,fst_inr,snd_inr,fst_inl,snd_inl,
    zero_add,add_zero,zero_mul,one_mul,↓reduceIte,Bool.false_eq_true] <;>
    first | rfl | apply TrivSqZeroExt.ext <;>
      simp only [fst_mul,DualNumber.snd_mul,fst_inr,snd_inr,fst_inl,snd_inl,
        fst_zero,snd_zero,zero_add,add_zero,zero_mul,mul_zero,one_mul]
  rfl

variable {p : ℕ} [hp : Fact p.Prime] [Fintype F] [CharP F p]

theorem prime_scalar : scalar (ZMod p) := by
  have : Fact (Nat.card (ZMod p)).Prime := ⟨by rw [Nat.card_zmod];exact hp.out⟩
  exact fun H => H.eq_bot_or_eq_top_of_prime_card

theorem retract (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ χ : F →+ ZMod p, χ 1 = 1 := by
  obtain ⟨f,_,hf⟩ := separate (N := p) (G := F)
    (fun x => by rw [nsmul_eq_mul,CharP.cast_eq_zero F p,zero_mul])
    (show (1:F) ∉ (⊥ : AddSubgroup F) by simp)
  exact ⟨(AddMonoidHom.mulLeft (f 1)⁻¹).comp f,inv_mul_cancel₀ hf⟩

end
end ModuleSAT.TwoForm

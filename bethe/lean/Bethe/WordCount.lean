module
public import Bethe.SampleTypes
public import Bethe.PaperFinite
public import Bethe.Potts
@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Finset Real
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ}

def freq (x : Fin m → X) (i : X) := Fintype.card {j // x j = i}
def Words (m : ℕ) (n : X → ℕ) := {x : Fin m → X // freq x = n}
instance (m : ℕ) (n : X → ℕ) : Fintype (Words m n) := by unfold Words;infer_instance

def vol (m : ℕ) (n : X → ℕ) : ℝ := Fintype.card (Words m n)

omit [Fintype X] in
theorem freq_perm (x : Fin m → X) (σ : Equiv.Perm (Fin m)) :
    freq (x ∘ σ) = freq x :=
  funext fun _ => Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))

theorem freq_sum (x : Fin m → X) :
    ∑ i, freq x i = m := by
  simp only [freq,← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv x),Fintype.card_fin]

theorem freq_eval {S : Type} [AddCommMonoid S] (x : Fin m → X) (f : X → S) :
    ∑ j, f (x j) = ∑ i, freq x i • f i := by
  rw [← Fintype.sum_fiberwise x (fun j => f (x j))]
  apply sum_congr rfl
  intro i _
  simp only [freq,← card_univ,← sum_const]
  exact sum_congr rfl fun j _ => congrArg f j.property

omit [Fintype Y] in
theorem freq_comp (x : Fin m → X) (f : X → Y) (j : Y) :
    freq (f ∘ x) j = ∑ i, freq x i * (if f i = j then 1 else 0) := by
  have h := freq_eval x (fun i => if f i = j then (1:ℕ) else 0)
  simpa only [freq,Fintype.card_subtype,sum_boole,Nat.cast_id,smul_eq_mul,Function.comp_apply] using h

theorem words_nonempty {n : X → ℕ} (h : ∑ i, n i = m) : Nonempty (Words m n) := by
  let e : Fin m ≃ Σ i, Fin (n i) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma,h])
  refine ⟨⟨fun j => (e j).1,funext fun i => ?_⟩⟩
  have hh := Fintype.card_congr (e.subtypeEquiv (p:=fun j => (e j).1=i)
    (q:=fun z => z.1=i) fun _ => Iff.rfl)
  refine hh.trans ?_
  rw [Fintype.card_subtype,card_filter,Fintype.sum_sigma]
  simp [apply_ite]

theorem vol_pos {n : X → ℕ} (h : ∑ i, n i = m) : 0 < vol m n := by
  have := words_nonempty h
  exact Nat.cast_pos.mpr Fintype.card_pos

def Align (x y : Fin m → X) := {σ : Equiv.Perm (Fin m) // x ∘ σ = y}
instance (x y : Fin m → X) : Fintype (Align x y) := by unfold Align;infer_instance

def alignEquiv (x y : Fin m → X) :
    Align x y ≃ (∀ i, {j // y j = i} ≃ {j // x j = i}) where
  toFun σ i := σ.val.subtypeEquiv fun j => by
    have h := congrFun σ.property j
    change x (σ.val j) = y j at h
    simp only [h]
  invFun e := ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩
  left_inv σ := by
    apply Subtype.ext;ext i;rfl
  right_inv e := by
    funext i;ext j
    obtain ⟨j,rfl⟩ := j
    rfl

theorem align_card {x y : Fin m → X} (h : freq x = freq y) :
    Fintype.card (Align x y) = ∏ i, (freq y i).factorial := by
  rw [Fintype.card_congr (alignEquiv x y),Fintype.card_pi]
  exact prod_congr rfl fun i _ => Fintype.card_equiv
    (Fintype.equivOfCardEq (congrFun h.symm i : freq y i = freq x i))

theorem vol_exact {n : X → ℕ} (h : ∑ i, n i = m) :
    vol m n * ∏ i, ((n i).factorial:ℝ) = (m.factorial:ℝ) := by
  obtain ⟨x,hx⟩ := words_nonempty h
  let f (σ : Equiv.Perm (Fin m)) : Words m n := ⟨x ∘ σ,(freq_perm ..).trans hx⟩
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have ht (y : Words m n) : Fintype.card {σ // f σ = y} = ∏ i, (n i).factorial := by
    have he := Fintype.card_congr ((Equiv.refl (Equiv.Perm (Fin m))).subtypeEquiv
      (p:=fun σ => f σ = y) (q:=fun σ : Equiv.Perm (Fin m) => x ∘ σ = y.val) fun σ => Subtype.ext_iff)
    refine he.trans ((align_card (hx.trans y.property.symm)).trans ?_)
    rw [y.property]
  rw [Fintype.card_sigma,Fintype.card_perm,Fintype.card_fin] at hh
  simp only [ht,sum_const,card_univ,smul_eq_mul] at hh
  unfold vol
  exact_mod_cast hh

end
end Bethe.PaletteCount

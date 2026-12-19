module

public import RowLP.Result

@[expose] public section

/-! Exact standard-form LP. No inequality other than nonnegativity.
The positive entries of an optimizer report the relative permutations. -/

namespace RowLP.Program
open Finset hiding diag
open MultiView.Many
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

abbrev Row (V I : Type*) := V × I
abbrev Column (V I : Type*) := Tuple V I

theorem columns (V I : Type*) [Fintype V] [Fintype I] [DecidableEq V] :
    Fintype.card (Column V I) = Fintype.card I ^ Fintype.card V := by
  simp [Column, Tuple]

theorem rows (V I : Type*) [Fintype V] [Fintype I] :
    Fintype.card (Row V I) = Fintype.card V * Fintype.card I := Fintype.card_prod _ _

def coefficient (r : Row V I) (e : Column V I) : ℤ := if e r.1 = r.2 then 1 else 0

omit [Fintype V] [LinearOrder V] [Fintype I] in
theorem binary (r : Row V I) (e : Column V I) :
    coefficient r e = 0 ∨ coefficient r e = 1 := by unfold coefficient; split <;> simp

omit [LinearOrder V] in
theorem column_nonzeros (e : Column V I) :
    (univ.filter (fun r : Row V I => coefficient r e ≠ 0)).card = Fintype.card V := by
  classical
  let f (v : V) := (v,e v)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have h : univ.filter (fun r : Row V I => coefficient r e ≠ 0) = univ.image f := by
    ext ⟨v,i⟩
    simp [f,coefficient]
  rw [h,card_image_of_injective _ hi,card_univ]

def Accepts (x : Column V I → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ r, ∑ j, (coefficient r j:ℝ)*x j = 1

theorem equivalent (x : Column V I → ℝ) : Accepts x ↔ Rows x := by
  refine ⟨fun h => ⟨h.1, fun a i => ?_⟩,fun h => ⟨h.nonneg, fun r => ?_⟩⟩
  · simpa [coefficient,ite_mul] using h.2 (a,i)
  · simpa [coefficient,ite_mul] using h.rows r.1 r.2

def Optimal (b : Column V I → ℤ) (x : Column V I → ℝ) : Prop :=
  Accepts x ∧ ∀ y, Accepts y → ∑ j, y j * (b j:ℝ) ≤ ∑ j, x j * (b j:ℝ)

def Solves (a : V) (σ : Orders V I) (b : Column V I → ℤ) : Prop :=
  (∃ x, Optimal b x) ∧ ∀ x, Optimal b x → x = plan σ (truth a)

/-- A common positive scaling makes all the quantized coefficients
integers without changing the optimum. -/
theorem solves_scaled {a : V} {σ : Orders V I} {b : Column V I → ℤ}
    {w : Tuple V I → ℝ} {t : ℝ} (ht : 0 < t) (hs : ∀ e, (b e:ℝ) = t * w e)
    (hw : Wins a σ w) :
    Solves a σ b := by
  let z := plan σ (truth a)
  have hz := (equivalent z).mpr hw.1
  have eq (y : Column V I → ℝ) : ∑ j, y j * (b j:ℝ) = t * value w y := by
    simp only [value,hs,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have strict (y : Column V I → ℝ) (hy : Accepts y) (hne : y ≠ z) :
      ∑ j, y j * (b j:ℝ) < ∑ j, z j * (b j:ℝ) := by
    rw [eq,eq]
    exact mul_lt_mul_of_pos_left (hw.2 y ((equivalent y).mp hy) hne) ht
  refine ⟨⟨z,hz,fun y hy => ?_⟩, ?_⟩
  · by_cases he : y = z
    · rw [he]
    · exact (strict y hy he).le
  · intro y hy
    by_contra hn
    exact (strict y hy.1 hn).not_ge (hy.2 z hz)

def reports (x : Column V I → ℝ) (a b : V) (i j : I) : Prop :=
  ∃ e : Tuple V I, e a = i ∧ e b = j ∧ 0 < x e

theorem readout {a : V} {σ : Orders V I} {w : Column V I → ℤ}
    (h : Solves a σ w) {x : Column V I → ℝ} (hx : Optimal w x)
    (b : V) (i j : I) :
    reports x a b i j ↔ j = (σ b).symm (σ a i) := by
  unfold reports
  rw [h.2 x hx]
  constructor
  · rintro ⟨e,hi,hj,he⟩
    have hdiag : reindex σ e = diag (reindex σ e a) := by
      by_contra hn
      simp [plan,truth,hn] at he
    have hh : σ b (e b) = σ a (e a) := congrFun hdiag b
    rw [hi,hj] at hh
    exact (Equiv.eq_symm_apply _).mpr hh
  · rintro rfl
    let e (v : V) := (σ v).symm (σ a i)
    have hd : reindex σ e = diag (σ a i) := by funext v; simp [reindex,diag,e]
    refine ⟨e,by simp [e],rfl,?_⟩
    rw [plan,hd,truth,ite_eq_left (show diag (σ a i) = diag (diag (σ a i) a) from rfl)]
    exact zero_lt_one

end
end RowLP.Program

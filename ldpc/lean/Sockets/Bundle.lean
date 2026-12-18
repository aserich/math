module
public import Sockets.Quote

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T X U I : Type} {k d : ℕ} {a b : ℝ} {D : Fin k → Rate T} {L : Rate T}

/-- Commutative products of finitely supported observations. -/
structure Bundle (S : Type) where
  rate : Rate S
  ok : ∃ b, Block rate b

namespace Bundle

theorem ext {x y : Bundle S} (e : x.rate = y.rate) : x = y := by
  cases x
  cases y
  congr

def pack {L : Rate S} (h : Block L b) : Bundle S := ⟨L,_,h⟩

instance : One (Bundle S) := ⟨pack (blank (b := 1) le_rfl)⟩
instance : Mul (Bundle S) where
  mul x y := ⟨x.rate ⋆ₛ y.rate,by
    obtain ⟨_,h⟩ := x.ok
    obtain ⟨_,r⟩ := y.ok
    exact ⟨_,h.times r⟩⟩

@[simp] theorem rate_pack {L : Rate S} (h : Block L b) : (pack h).rate = L := rfl
@[simp] theorem rate_one : (1 : Bundle S).rate = skipObs := rfl
@[simp] theorem rate_mul (x y : Bundle S) : (x*y).rate = x.rate ⋆ₛ y.rate := rfl

instance : CommMonoid (Bundle S) where
  mul_assoc _ _ _ := ext (together_assoc _ _ _)
  one_mul _ := ext (skip_together _)
  mul_one _ := ext (together_skip _)
  mul_comm x y := by
    obtain ⟨_,h⟩ := x.ok
    obtain ⟨_,r⟩ := y.ok
    exact ext (h.exchange r)

theorem rate_prod (v : Fin k → Bundle S) :
    (∏ i, v i).rate = stack (fun i => (v i).rate) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ,rate_mul,ih,stack_next]
    rfl

theorem merge {V W : Fin k → Rate S} (v : ∀ i, Block (V i) a) (w : ∀ i, Block (W i) b) :
    stack (fun i => V i ⋆ₛ W i) = stack V ⋆ₛ stack W := by
  have he := congrArg (rate (S := S)) (prod_mul_distrib (s := univ)
    (f := fun i => pack (v i)) (g := fun i => pack (w i)))
  simpa only [rate_mul,rate_prod,rate_pack] using! he

theorem rearrange {V W : Fin k → Rate S} (v : ∀ i, Block (V i) a) (e : Equiv.Perm (Fin k))
    (h : ∀ i, V (e i) = W i) : stack V = stack W := by
  have he := congrArg (rate (S := S)) (Equiv.prod_comp e fun i => pack (v i))
  simp only [rate_prod,rate_pack,h] at he
  exact he.symm

theorem place {V W : Fin k → Rate S} {A : Fin d → Rate S} (v : ∀ i, Block (V i) a)
    (l : ∀ i, Block (W i) a) (h : ∀ j, Block (A j) b)
    {r : Fin d → Fin k} (hr : Function.Injective r)
    (hin : ∀ j, W (r j) = V (r j) ⋆ₛ A j)
    (hout : ∀ i, (∀ j, i ≠ r j) → W i = V i) :
    stack W = stack V ⋆ₛ stack A := by
  let Z (i : Fin k) (j : Fin d) : Bundle S := if i = r j then pack (h j) else 1
  have he (i) : pack (l i) = pack (v i) * ∏ j, Z i j := by
    by_cases hh : ∃ j, i = r j
    · obtain ⟨j,rfl⟩ := hh
      simp only [Z,hr.eq_iff,Fintype.prod_ite_eq]
      exact ext (hin j)
    push Not at hh
    simp only [Z,hh,ite_false,prod_const_one,mul_one]
    exact ext (hout i hh)
  have hh (j) : (∏ i, Z i j) = pack (h j) := by simp [Z]
  have hx : (∏ i, pack (l i)) = (∏ i, pack (v i)) * ∏ j, pack (h j) := by
    simp only [he,prod_mul_distrib]
    rw [Finset.prod_comm]
    simp only [hh]
  simpa only [rate_mul,rate_prod,rate_pack] using! congrArg rate hx

end Bundle

end
end Sockets


module
public import UE.BinaryKernel

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Parity
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


def sign (x : Bit) : ℝ := if x = 0 then 1 else -1

theorem sign_zero : sign 0 = 1 := ite_eq_left rfl

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  have ht : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases ht a with rfl|rfl <;> rcases ht b with rfl|rfl <;>
    norm_num [sign,show (1:Bit)+1 = 0 by decide]

theorem sign_sum (u : Row Bit k) : sign (∑ i, u i) = ∏ i, sign (u i) := by
  induction k with
  | zero => simp [sign_zero]
  | succ k ih =>
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ,sign_add,ih]

def redundant (x : Table V m k) (e : Row V k) := ∀ v, kernel x v → value e v = 0

def character (x : Table V m k) (e : Row V k) :=
  ∑ v, mask (kernel x v) * sign (value e v)

/-- Orthogonality on the solution subspace. -/
theorem character_identity (x : Table V m k) (e : Row V k) :
    character x e = count x * mask (redundant x e) := by
  by_cases hh : redundant x e
  · rw [keep hh,mul_one]
    apply sum_congr rfl
    intro v _
    by_cases h : kernel x v
    · rw [hh v h,sign_zero,mul_one]
    rw [drop h,zero_mul]
  rw [drop hh,mul_zero]
  unfold redundant at hh
  push Not at hh
  obtain ⟨w,hw,he⟩ := hh
  let f (z : V → Bit) := mask (kernel x z) * sign (value e z)
  have h (z : V → Bit) : f (z+w) = -f z := by
    have hm : kernel x (z+w) = kernel x z := by
      unfold kernel; simp only [value_add,hw _,add_zero]
    simp only [f,hm,value_add,sign_add,show sign (value e w) = -1 from ite_eq_right he,
      mul_one,mul_neg]
  have hi := Equiv.sum_comp (Equiv.addRight w) f
  change (∑ z, f (z+w)) = character x e at hi
  simp only [h,sum_neg_distrib] at hi
  change -character x e = character x e at hi
  linarith

theorem count_next (x : Table V m k) (e : Row V k) :
    2 * count (Fin.cons e x : Table V (m+1) k) = count x + character x e := by
  unfold count character
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [cons_iff,mask_and]
  by_cases h : value e v = 0
  · rw [keep h,h,sign_zero]; ring
  rw [drop h,sign,ite_eq_right h];ring

theorem cost_step (x : Table V m k) (e : Row V k) :
    cost (Fin.cons e x : Table V (m+1) k) = cost x + mask (redundant x e) := by
  have ht := count_next x e
  let y : Table V (m+1) k := Fin.cons e x
  rw [character_identity] at ht
  by_cases h : redundant x e
  · rw [keep h,mul_one] at ht
    have heq : count y = count x := by linarith
    change cost y = _
    rw [cost,cost,heq,Nat.cast_succ,keep h]
    ring
  rw [drop h,mul_zero,add_zero] at ht
  have heq : log 2 + log (count y) = log (count x) := by
    rw [← log_mul (by norm_num) (count_pos y).ne',ht]
  change cost y = _
  rw [cost,cost,← heq,Nat.cast_succ,drop h,add_div,
    div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  ring

/-- Sign average on S with respect to a common label. -/
def restrictedSign (S : Finset V) (v : V → Bit) (b : Bit) (i : V) :=
  token i S * sign (v i - b)

omit [Fintype V] in
theorem restricted_point (S : Finset V) (v : V → Bit) (b : Bit) (i : V) :
    restrictedSign S v b i = 2 * token i (group v b S) - token i S := by
  by_cases hi : i ∈ S <;> by_cases he : v i = b <;>
    simp [restrictedSign,token,sign,group,hi,he,sub_eq_zero]
  norm_num

omit [Fintype V] in
theorem restricted_product (S : Finset V) (e : Row V k) (v : V → Bit) {b : Bit}
    (hb : (checks k).common b) :
    (∏ j, restrictedSign S v b (e j)) = inside e S * sign (value e v) := by
  have hc : (∑ _ : Fin k, b) = 0 := hb () (by simp [checks,uniformLaw,Dist.uniform])
  rw [inside_product,value]
  simp only [restrictedSign,prod_mul_distrib]
  rw [← sign_sum (fun i => v (e i) - b),sum_sub_distrib,hc,sub_zero]

theorem restricted_average [Nonempty V] (S : Finset V) (v : V → Bit) (b : Bit) :
    (uniformLaw V).E (restrictedSign S v b) =
    (2 * (group v b S).card - S.card) / (Fintype.card V:ℝ) := by
  simp_rw [show restrictedSign S v b = (fun i => 2 * token i (group v b S) - token i S) from
    funext (restricted_point S v b)]
  rw [Dist.sub,Dist.left]
  change 2 * rateIn (uniformLaw V) _ - rateIn (uniformLaw V) _ = _
  rw [mass_unif,mass_unif,sub_div,mul_div_assoc]

end Parity
end
end UE

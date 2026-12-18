module
public import UE.ParityCharacter
public import UE.Catalogue

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Parity
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]


def affine (k : ℕ) (P : UE.Dist Bit) : Rules Bit Bit k where
  law := P
  test b u := ∑ j, u j = b
  ue := by
    intro b i u
    simp only [sum_update_of_mem (mem_univ i)]
    exact ⟨_,sub_add_cancel b _, fun _ h => eq_sub_of_add_eq h⟩

def biased : UE.Dist Bit :=
  ⟨fun b => if b = 0 then 9/10 else 1/10,
    fun b => by dsimp; split <;> norm_num, by norm_num [Bit, Fin.sum_univ_succ]⟩

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem word_chance (P : UE.Dist Bit) (x : Table V m k) (v : V → Bit) :
    (iid P m).E (fun b => mask (solves (affine k P) (x,b) v)) =
      ∏ i, P (value (x i) v) := by
  rw [show (iid P m).E (fun b => mask (solves (affine k P) (x,b) v)) = _
    from fixed_assignment (affine k P) x v]
  refine prod_congr rfl fun i _ => ?_
  change ∑ b, P b * mask (value (x i) v = b) = _
  simp [mask_def]

theorem biased_zero (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k m : ℕ) :
    chance (game (affine k biased) V m) (fun X => solves (affine k biased) X 0) =
      (9/10:ℝ)^m := by
  rw [chance,game,Dist.prod_E]
  refine Eq.trans (Dist.eq _ (g := fun _ => (9/10:ℝ)^m) ?_) (Dist.const _ _)
  intro x
  rw [show (affine k biased).law = biased from rfl, word_chance]
  simp [value,biased, div_pow]

theorem biased_expectation (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k : ℕ) :
    (1/2:ℝ)^Fintype.card V < (game (affine k biased) V (2*Fintype.card V)).E
      (found (affine k biased)) := by
  have hc := biased_zero V k (2*Fintype.card V)
  rw [pow_mul] at hc
  refine lt_of_lt_of_le ((pow_lt_pow_left₀ (by norm_num : (1/2:ℝ) < (9/10)^2)
    (by norm_num) (Fintype.card_pos (α := V)).ne').trans_eq hc.symm) ?_
  exact Dist.mono _ fun X => single_le_sum (f := fun v => mask (solves (affine k biased) X v))
    (fun _ _ => mask_nn _) (mem_univ 0)

def fair (k : ℕ) := affine k (uniformLaw Bit)

theorem mean_one (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k m : ℕ) :
    (game (fair k) V m).E (normalized (fair k)) = 1 := by
  unfold normalized
  rw [Dist.right,game,Dist.prod_E]
  have hw (x : Table V m k) :
      (iid (fair k).law m).E (fun b => found (fair k) (x,b)) =
        (2:ℝ)^Fintype.card V * (2⁻¹:ℝ)^m := by
    unfold found
    rw [Dist.sum]
    simp only [fair, show (affine k (uniformLaw Bit)).law = uniformLaw Bit from rfl,
      word_chance]
    simp [uniformLaw, Dist.uniform, Bit]
  simp only [hw, Dist.const, scale_exact, Fintype.card_fun, Bit, Fintype.card_fin, Nat.cast_pow]
  norm_num
  field_simp
  rw [← mul_pow]; norm_num


def diffWord (S : Finset V) (i : V) : Bit := if i ∈ S then 1 else 0

omit [Fintype V] [Nonempty V] in
theorem diffWord_inj (v : V → Bit) : Function.Injective (fun S => v + diffWord S) := by
  intro S T h
  have he := add_left_cancel h
  ext i
  have := congrFun he i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [diffWord]

theorem even_chance (S : Finset V) (k : ℕ) :
    chance (iid (uniformLaw V) k) (fun u => value u (diffWord S) = 0) =
      (1 + (1 - 2 * (S.card / (Fintype.card V:ℝ)))^k) / 2 := by
  have hr : (uniformLaw V).E (fun i => sign (diffWord S i)) =
      1 - 2 * (S.card / (Fintype.card V:ℝ)) := by
    rw [← mass_unif, rateIn, ← Dist.left, ← Dist.const (uniformLaw V) 1, ← Dist.sub]
    refine Dist.eq _ fun i => ?_
    by_cases h : i ∈ S <;> norm_num [diffWord,sign,h,token]
  have hid (b : Bit) : mask (b = 0) = (1 + sign b)/2 := by
    by_cases h : b = 0 <;> norm_num [mask,sign,h]
  simp only [chance, hid, value, sign_sum]
  rw [Dist.div, Dist.add, Dist.const, iid_mult _ (fun i => sign (diffWord S i)), hr]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem both_solve (x : Table V m k) (b : Config Bit m) (v w : V → Bit) :
    (solves (fair k) (x,b) v ∧ solves (fair k) (x,b) (v+w)) ↔
      (solves (fair k) (x,b) v ∧ kernel x w) := by
  change ((∀ i, value (x i) v = b i) ∧ (∀ i, value (x i) (v+w) = b i)) ↔ _
  refine and_congr_right fun hv => forall_congr' fun i => ?_
  rw [value_add, hv, add_eq_left]

theorem pair_probability (v : V → Bit) (S : Finset V) (k m : ℕ) :
    (game (fair k) V m).E (fun X => mask (solves (fair k) X v) *
      mask (solves (fair k) X (v + diffWord S))) =
      ((1 + (1 - 2 * (S.card / (Fintype.card V:ℝ)))^k) / 2)^m * (2⁻¹:ℝ)^m := by
  rw [game,Dist.prod_E,← even_chance, chance, ← iid_mult, ← Dist.right]
  refine Dist.eq _ fun x => ?_
  simp only [← mask_and, both_solve]
  simp only [mask_and, Dist.right, kernel, mask_all]
  rw [show (fair k).law = uniformLaw Bit from rfl, show fair k = affine k (uniformLaw Bit) from rfl,
    word_chance,mul_comm]
  simp [uniformLaw, Dist.uniform, Bit]


theorem slice_second (m k l : ℕ) :
    (Fintype.card (V → Bit):ℝ) * (Nat.choose (Fintype.card V) l : ℝ) *
      (((1 + (1 - 2 * (l / (Fintype.card V:ℝ)))^k) / 2)^m * (2⁻¹:ℝ)^m) ≤
      (game (fair k) V m).E (fun X => found (fair k) X ^ 2) := by
  let C := (univ : Finset V).powersetCard l
  let F (v w : V → Bit) := (game (fair k) V m).E (fun X =>
    mask (solves (fair k) X v) * mask (solves (fair k) X w))
  unfold found
  simp only [sq, sum_mul_sum, Dist.sum]
  change _ ≤ ∑ v, ∑ w, F v w
  rw [mul_assoc]
  conv_lhs =>
    rw [← card_univ (α := V → Bit), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (C.image (fun S => v + diffWord S))) (f := F v)
    (fun _ _ _ => Dist.nonneg _ (fun _ => mul_nonneg (mask_nn _) (mask_nn _))))
  rw [sum_image (diffWord_inj v).injOn]
  have hc : C.card = Nat.choose (Fintype.card V) l := by simp [C]
  rw [← hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun S hS => ?_
  unfold F
  rw [pair_probability,(mem_powersetCard.mp hS).2]

theorem second_moment (m k l : ℕ) :
    (2:ℝ)⁻¹ ^ Fintype.card V * (Nat.choose (Fintype.card V) l : ℝ) *
      (1 + (1 - 2 * (l / (Fintype.card V:ℝ)))^k)^m ≤
      (game (fair k) V m).E (fun X => normalized (fair k) X ^ 2) := by
  simp only [normalized, mul_pow, Dist.right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (slice_second (V := V) m k l) (sq_nonneg _))
  rw [scale_exact]
  simp only [Bit, Fintype.card_fun, Fintype.card_fin, Nat.cast_ofNat,Nat.cast_pow,
    inv_pow, div_pow]
  apply le_of_eq
  field_simp

def varianceInput (t : ℕ) :=
  (2:ℝ)⁻¹^(10*t) * Nat.choose (10*t) t * (1+(4/5:ℝ)^3)^(9*t)

theorem untruncated (h : Fintype.card V = 10*n) :
    varianceInput n ≤
      (game (fair 3) V (9*n)).E (fun X => normalized (fair 3) X ^ 2) := by
  have hn : n ≠ 0 := by
    intro he
    have := Fintype.card_pos (α := V)
    omega
  have hb := second_moment (V := V) (9*n) 3 n
  rw [h,Nat.cast_mul,Nat.cast_ofNat,show 1 - 2 * ((n:ℝ) / (10*n)) = 4/5 by
    field_simp; norm_num] at hb
  exact hb

end Parity


module
public import Bethe.WordEdge

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} {X : Type} [Fintype X] [DecidableEq X]
variable {m : ℕ} {S : Type} [AddCommMonoid S]

structure Consistent (G : Graph) (d : S) (p : G.V → X → S) (r : G.E → X × X → S) : Prop where
  site : ∀ i, ∑ a, p i a = d
  left : ∀ e, p (G.left e) = rows (r e)
  right : ∀ e, p (G.right e) = cols (r e)

omit [DecidableEq X] in
theorem Consistent.pair {d : S} {p : G.V → X → S} {r : G.E → X × X → S}
    (h : Consistent G d p r) (e : G.E) : ∑ a, r e a = d := by
  rw [Fintype.sum_prod_type]
  exact (h.left e ▸ h.site (G.left e) : ∑ i, rows (r e) i = d)

def pin (i : X) (b : ℝ) (j : X) : ℝ := if j=i then b else 0
def equal (w : ℝ) (a : X × X) := if a.1 = a.2 then log (1+w) else 0

variable (M : Model G) (plus : X) (x : G.V → Fin m → X)

def reward (σ : G.Sheets m) :=
  exp (∑ v, ∑ i, pin plus (M.b v) (x v i)) *
  ∏ e, exp (∑ i, equal (M.w e) (x (G.left e) i,x (G.right e) (σ e i)))

theorem reward_sum [NeZero m] (h : M.c = (Fintype.card X:ℝ)-1) (σ : G.Sheets m) :
    (∑ x : G.V → Fin m → X, reward M plus x σ) =
      (G.lift σ).Z M.c (M.b ∘ Prod.fst) (M.w ∘ Prod.fst) := by
  rw [h,← Graph.marked_potts _ plus,Graph.potts]
  let E : (G.V → Fin m → X) ≃ ((G.lift σ).V → X) := (Equiv.curry G.V (Fin m) X).symm
  let _ : DecidableEq (G.lift σ).V := fun a b => Classical.propDecidable (a = b)
  apply Fintype.sum_equiv E
  intro x
  change _ = exp (∑ z : G.V × Fin m, pin plus (M.b z.1) (x z.1 z.2)) *
    ∏ z : G.E × Fin m, (1 + if x (G.left z.1) z.2 = x (G.right z.1) (σ z.1 z.2)
      then M.w z.1 else 0)
  rw [reward,Fintype.prod_prod_type,Fintype.sum_prod_type]
  congr 1
  apply prod_congr rfl
  intro e _
  rw [exp_sum]
  apply prod_congr rfl
  intro i _
  unfold equal
  split
  · exact exp_log (add_pos_of_pos_of_nonneg one_pos (M.hw e))
  · simp

theorem reward_total [NeZero m] (h : M.c = (Fintype.card X:ℝ)-1) :
    (∑ x : G.V → Fin m → X, ∑ σ : G.Sheets m, reward M plus x σ) ≤
      (∏ _ : G.E, (m.factorial:ℝ)) * (G.Z M.c M.b M.w)^m := by
  rw [sum_comm]
  have hh := sum_le_sum (s:=univ) fun (σ : G.Sheets m) _ =>
    (reward_sum M plus h σ).trans_le (Graph.lift_Z σ M.hc M.hb M.hw)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Graph.Sheets,Fintype.card_fun,
    Fintype.card_perm,Fintype.card_fin,Nat.cast_pow,prod_const] using hh

variable {p : G.V → X → ℕ} {r : G.E → X × X → ℕ}

omit [DecidableEq X] in
theorem payoff_nn (u : X × X → ℝ) (m : ℕ) (n : X × X → ℕ) :
    0 ≤ payoff m n u := by unfold payoff vol; positivity

theorem row_bound (hp : Consistent G m p r) (hx : ∀ v, freq (x v) = p v) :
    exp (∑ v, block (p v) (pin plus (M.b v))) * (∏ e, payoff m (r e) (equal (M.w e))) ≤
      ∑ σ : G.Sheets m, reward M plus x σ := by
  unfold reward
  rw [← Finset.mul_sum]
  have h1 : (∑ v, ∑ i, pin plus (M.b v) (x v i)) = ∑ v, block (p v) (pin plus (M.b v)) :=
    sum_congr rfl fun v _ => block_word _ (hx v) _
  rw [h1,← Fintype.prod_sum (κ:=fun _ : G.E => Equiv.Perm (Fin m))
    (fun e σ => exp (∑ i, equal (M.w e) (x (G.left e) i,x (G.right e) (σ i))))]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact Finset.prod_le_prod₀ (fun _ _ => payoff_nn ..) (fun e _ =>
    kernel_bound _ ((hx _).trans (hp.left e)) ((hx _).trans (hp.right e)))

theorem type_bound [NeZero m] (h : M.c = (Fintype.card X:ℝ)-1) (hp : Consistent G m p r) :
    (∏ v, vol m (p v)) * (exp (∑ v, block (p v) (pin plus (M.b v))) *
      ∏ e, payoff m (r e) (equal (M.w e))) ≤
      (∏ _ : G.E, (m.factorial:ℝ)) * (G.Z M.c M.b M.w)^m := by
  let f (a : ∀ v, Words m (p v)) (v : G.V) := (a v).val
  let F (x : G.V → Fin m → X) := ∑ σ : G.Sheets m, reward M plus x σ
  have hi : Function.Injective f := by
    intro a b h; funext v;exact Subtype.ext (congrFun h v)
  have hh := sum_le_sum (s:=univ) fun a _ => row_bound M plus (f a) hp (fun i => (a i).property)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_pi,Nat.cast_prod] at hh
  refine hh.trans (le_trans ?_ (reward_total M plus h))
  change ∑ i, F (f i) ≤ ∑ x, F x
  rw [← sum_image hi.injOn]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro x _ _
  exact sum_nonneg (fun _ _ => by unfold reward;positivity)
end
end Bethe.PaletteCount

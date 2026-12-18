module
public import UE.Bracket

@[expose] public section
open UE UE.Statement Filter Finset Real
namespace UE.Predicate

variable {G : Type} [Group G] {k : ℕ}

/-- The product is in slot order, with no commutativity assumption. -/
def productRow (b : G) (x : Fin k → G) : Prop := (List.ofFn x).prod = b

theorem product_ue (b : G) (j : Fin k) (x : Fin k → G) :
    ∃! a, productRow b (Function.update x j a) := by
  induction k generalizing b with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    let t := fun i : Fin k => x i.succ
    refine Fin.cases ?_ (fun i => ?_) j
    · have h (a : G) : productRow b (Function.update x 0 a) ↔
          a = b * (List.ofFn t).prod⁻¹ := by
        simp [productRow,List.ofFn_succ,t,eq_mul_inv_iff_mul_eq]
      simp_rw [h]
      exact existsUnique_eq
    · have h (a : G) : productRow b (Function.update x i.succ a) ↔
          productRow ((x 0)⁻¹ * b) (Function.update t i a) := by
        have ht : (fun r : Fin k => Function.update x i.succ a r.succ) =
            Function.update t i a := by
          ext r
          by_cases hr : r = i <;> simp [hr,t]
        simp only [productRow,List.ofFn_succ,List.prod_cons,ht,
          Function.update_of_ne (Fin.succ_ne_zero i).symm,eq_inv_mul_iff_mul_eq]
      simp_rw [h]
      exact ih _ i t

/-- The two fixed-margin failure probabilities for ordered rows with distinct variables.
The mark is the right hand side. No group element solves all supported
equations as a constant word. -/
theorem group_threshold [Fintype G] [DecidableEq G] (hk : 3 ≤ k)
    (w : G → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (hc : ¬∃ x : G, ∀ b, 0 < w b → productRow (k := k) b (fun _ => x))
    {z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    {δ : ℝ} (hd : 0 < δ) :
    (∀ a : ℝ, 0 ≤ a → a < g k z → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n →
      probability w (productRow (k := k)) True n m (fun D => ¬D.Nonempty) ≤ δ) ∧
    (∀ a : ℝ, g k z < a → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n ≤ (m:ℝ) →
      probability w (productRow (k := k)) True n m Finset.Nonempty ≤ δ) := by
  classical
  let W : Rules G G k := ⟨⟨w,hw,hs⟩,productRow,product_ue⟩
  constructor
  · intro a ha0 ha
    filter_upwards [low_threshold W hk hz he ha0 ha 0 zero_lt_one hd,eventually_ge_atTop k]
      with n h hn
    have : NeZero n := ⟨by omega⟩
    intro m hm
    change probability W.law W.test True n m _ ≤ δ
    rw [← read_event,finite_event _ _ hn]
    refine le_trans (chance_mono _ ?_) (h (Fintype.card_fin n) hm (style True))
    intro X hX hu
    apply hX
    have hf := hu.1
    rwa [pool_size,Nat.cast_pos,card_pos] at hf
  · intro a ha
    filter_upwards [unsolvable W hk hz he ha hc hd,eventually_ge_atTop k] with n h hn
    have : NeZero n := ⟨by omega⟩
    intro m hm
    change probability W.law W.test True n m _ ≤ δ
    rw [← read_event,finite_event _ _ hn]
    refine le_trans (chance_mono _ ?_) (h (Fintype.card_fin n) hm (style True))
    rintro X ⟨x,hx⟩
    exact ⟨x,(mem_filter.mp hx).2⟩

end UE.Predicate

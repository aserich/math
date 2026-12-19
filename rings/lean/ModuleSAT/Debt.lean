module
public import ModuleSAT.OldPins

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

variable [NeZero n]

theorem iid_one {X : Type} [Fintype X] (q : Dist X) (i : Fin k) (f : X → ℝ) :
    (iid q k).E (fun v => f (v i)) = q.E f := by
  rw [iid_refresh q i]
  simp

def drift (K : Kernel G (n+1)) (v : Fin k → Fin n) :=
  fee ⊥ (down K) - fee ⊥ (frozen K ⊓ hold G v)

def debt (K : Kernel G (n+1)) (v : Fin k → Fin n) :=
  drift K v + mask (¬Perfect K v)

def budget (G : Type) [AddCommGroup G] [Finite G] (k d : ℕ) :=
  (1 + k / log (2:ℝ)) * ((k + 1:ℝ) * log (Nat.card G) / (d+1:ℝ))

theorem log_two : 0 < log 2 := Real.log_pos (by norm_num)

theorem budget_nn (G : Type) [AddCommGroup G] [Finite G] (k d : ℕ) :
    0 ≤ budget G k d := by
  have hh := group_nn G
  have hh' := log_two
  unfold budget
  positivity

theorem drift_nn (K : Kernel G (n+1)) (v : Fin k → Fin n) : 0 ≤ drift K v :=
  sub_nonneg.mpr (fee_mono _ (inf_le_left.trans (frozen_le K)))

theorem debt_nn (K : Kernel G (n+1)) (v : Fin k → Fin n) : 0 ≤ debt K v :=
  add_nonneg (drift_nn K v) (mask_nn _)

theorem drift_mean (A : Ensemble G (n+1)) (d k : ℕ) :
    ((oldPins A d).E fun K => (iid (uni n) k).E (drift K)) ≤
      (k+1:ℝ) * log (Nat.card G) / (d+1:ℝ) := by
  have hk := fee_stable (A.image frozen) d (j := k) (Below.rfl (pins n G k)) ⊥
  rw [← frozen_law,pins_raw,join_E,Dist.image_E,Dist.image_E] at hk
  unfold drift
  simp only [Dist.sub,Dist.const]
  simp only [Dist.image_E] at hk
  rw [add_mul,one_mul,add_div]
  linarith [freeze_price A d]

theorem shortfall_mean (K : Kernel G (n+1)) (k : ℕ) :
    (iid (uni n) k).E (shortfall K) ≤ k * (iid (uni n) k).E (drift K) := by
  have he := (batch_probe (point (frozen K)) ⊥ k).1
  change k * (point (frozen K) ⊠ₘ pins n G k).E (fee ⊥) ≤
    (point (frozen K)).E hsize - (point (frozen K) ⊠ₘ pins n G k).E hsize at he
  rw [join_cost,point_E,join_E,point_E,pins_raw,Dist.image_E,Dist.image_E] at he
  unfold shortfall drift
  rw [Dist.sub,Dist.sum,Dist.sub,Dist.const]
  have hh (i : Fin k) : ((iid (uni n) k).E fun v => hsize (proj (down K) (v i))) =
      fee ⊥ (down K) := by
    rw [fee_bot,empirical,Dist.image_E]
    exact iid_one (uni n) i (fun p => hsize (proj (down K) p))
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem debt_mean (A : Ensemble G (n+1)) (d k : ℕ) :
    ((oldPins A d).E fun K => (iid (uni n) k).E (debt K)) ≤ budget G k d := by
  have hh (K : Kernel G (n+1)) :
      (iid (uni n) k).E (debt K) ≤ (1 + k / log (2:ℝ)) * (iid (uni n) k).E (drift K) := by
    have he := ((iid (uni n) k).mono (shortfall_gap K)).trans (shortfall_mean K k)
    rw [Dist.right] at he
    unfold debt
    rw [Dist.add,add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add le_rfl ((le_div_iff₀ log_two).mpr he)
  apply le_trans ((oldPins A d).mono hh)
  rw [Dist.left]
  exact mul_le_mul_of_nonneg_left (drift_mean A d k)
    (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) log_two.le))

theorem debt_row (A : Ensemble G (n+1)) (d : ℕ) (w : Marks G F k) :
    ((oldPins A d).E fun K => (rowLaw w n).E (fun r => debt K r.2)) ≤ budget G k d := by
  simp only [rowLaw,Dist.prod_E,Dist.const]
  exact debt_mean _ _ _

end
end ModuleSAT


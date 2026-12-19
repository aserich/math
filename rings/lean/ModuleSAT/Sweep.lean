module
public import ModuleSAT.Row

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

def sweep {X : Type} [Fintype X] (d : ℕ) (f : ℕ → Dist X) :=
  (uni (d+1)).mix (fun i => f i)

theorem sweep_E {X : Type} [Fintype X] (d : ℕ) (f : ℕ → Dist X) (g : X → ℝ) :
    (sweep d f).E g = (∑ i ∈ range (d+1), (f i).E g) / (d+1:ℝ) := by
  rw [sweep,Dist.mix_E,uni,Dist.uniform_E,Fin.sum_univ_eq_sum_range (fun i => (f i).E g)]
  simp

theorem sweep_one {X : Type} [Fintype X] (f : ℕ → Dist X) : sweep 0 f = f 0 := by
  apply Dist.ext_E
  intro g
  simp [sweep_E]

theorem sweep_tail {X : Type} [Fintype X] (f : ℕ → Dist X) (g : X → ℝ) (d : ℕ) :
    (d+2:ℝ) * (sweep (d+1) f).E g = (d+1:ℝ) * (sweep d f).E g + (f (d+1)).E g := by
  rw [sweep_E,sweep_E,sum_range_succ _ (d+1),Nat.cast_succ]
  field_simp
  ring

theorem sweep_shift (d j : ℕ) (f : ℕ → ℝ) (hl : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ b) :
    (uni (d+1)).E (fun i => f i - f (i.val+j)) ≤ j * b / (d+1:ℝ) := by
  rw [uni,Dist.uniform_E,Fin.sum_univ_eq_sum_range (fun i => f i - f (i+j)),
    Fintype.card_fin,Nat.cast_succ,sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := sum_range_add f j (d+1)
  rw [Nat.add_comm,sum_range_add f (d+1),show (fun i => f (j+i)) = fun i => f (i+j)
    from funext fun _ => by rw [Nat.add_comm]] at he
  have hb : ∑ i ∈ range j, f i ≤ j * b := by
    simpa using sum_le_card_nsmul (range j) f b (fun _ _ => hu _)
  linarith [sum_nonneg (s := range j) (fun i _ => hl (d+1+i))]

theorem sweep_below {f : ℕ → Law G} (h : ∀ i j, i ≤ j → Below (f j) (f i)) (d : ℕ) :
    Below (f (d+1)) (sweep (d+1) f) ∧ Below (sweep (d+1) f) (sweep d f) := by
  have hh : Below (f (d+1)) (sweep d f) := by
    intro g hg
    rw [sweep,Dist.mix_E]
    exact (Dist.const _ _).symm.trans_le (Dist.mono _ fun i => h _ _ i.isLt.le _ hg)
  constructor <;> intro g hg
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < d+2 by positivity)
    rw [sweep_tail]
    linarith [mul_le_mul_of_nonneg_left (hh _ hg) (show (0:ℝ) ≤ d+1 by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d+2 by positivity)
  rw [sweep_tail]
  linarith [hh _ hg]

theorem charge_bill (μ : Law G) (x : Rate G) :
    charge x (bill μ) = μ.E (fun U => charge x (cost U)) :=
  charge_E μ x cost

theorem sweep_jensen (w : Marks G F k) {f : ℕ → Law G}
    (h : ∀ i j, i ≤ j → Below (f j) (f i)) (d : ℕ) :
    (uni (d+1)).E (fun i => gain w (f i)) ≤ gain w (sweep d f) := by
  rw [uni,Dist.uniform_E,Fin.sum_univ_eq_sum_range (fun i => gain w (f i)),Fintype.card_fin,
    Nat.cast_succ,div_le_iff₀ (by positivity)]
  induction d with
  | zero => simp [sweep_one]
  | succ d ih =>
    have h1 := gain_support w (.inl (sweep_below h d).2)
    have h2 := gain_support w (.inr (sweep_below h d).1)
    rw [charge_sub,charge_bill,charge_bill] at h1 h2
    have he := sweep_tail f (fun U => charge (inbox w (sweep (d+1) f)) (cost U)) d
    rw [sum_range_succ _ (d+1),Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ d+1 by positivity)]

end
end ModuleSAT


module
public import ModuleSAT.OneSlot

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
  {f g : Law G → ℝ}

def oldStep (w : Marks G F k) (A : Ensemble G (n+1)) (d : ℕ) :=
  oldPins (A ⊠ₘ wide (rowCut w n)) d

def newStep (w : Marks G F k) (A : Ensemble G (n+1)) (d : ℕ) :=
  oldPins (A ⊠ₘ rowCut w (n+1)) d

def remainder (G : Type) [AddCommGroup G] [Finite G] (n k d : ℕ) (a b : ℝ) :=
  k^2 * qn n^2 * a + qn n * (b * budget G k d)

theorem one_replacement (A : Ensemble G (n+1)) (w : Marks G F k) (d : ℕ)
    (test : Rate (Config G (n+1))) (main : Kernel G (n+1) → Row G F k n → ℝ)
    (hb : 0 ≤ b) (ho : ∀ K (r : Row G F k n), Osc (fun z => test (nextK K r z)) a)
    (he : ∀ K (r : Row G F k n), |linearPart (fun z => test (nextK K r z)) - main K r| ≤ b * debt K r.2) :
    |(newStep w A d).E test - (oldStep w A d).E test -
      qn n * (oldPins A d).E (fun K => (rowLaw w n).E (main K))| ≤ remainder G n k d a b := by
  let e (K : Kernel G (n+1)) (r : Row G F k n) := linearPart fun z => test (nextK K r z)
  have he' : |((oldPins A d).E fun K => (rowLaw w n).E (e K)) -
      ((oldPins A d).E fun K => (rowLaw w n).E (main K))| ≤ b * budget G k d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (debt_row A d w) hb)
    rw [← Dist.sub,← Dist.left]
    refine (Dist.abs_le _ _).trans (Dist.mono _ ?_)
    intro K
    rw [← Dist.sub,← Dist.left]
    exact (Dist.abs_le _ _).trans (Dist.mono _ (he K))
  have hl : |(newStep w A d).E test - (oldStep w A d).E test -
      qn n * ((oldPins A d).E fun K => (rowLaw w n).E (e K))| ≤ k^2 * qn n^2 * a := by
    rw [newStep,oldStep,oldPins_join,oldPins_join,new_row,old_row,← Dist.sub,← Dist.left,← Dist.sub]
    apply Dist.abs_bound
    intro K
    rw [← Dist.sub,← Dist.left,← Dist.sub]
    exact Dist.abs_bound _ fun r => flags_linear n (ho K r)
  rw [remainder,abs_le]
  have hp := (qn_pos n).le
  constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp he').1 hp,
    mul_le_mul_of_nonneg_left (abs_le.mp he').2 hp,(abs_le.mp hl).1,(abs_le.mp hl).2]

theorem old_change (A : Ensemble G (n+1)) (w : Marks G F k) (d : ℕ)
    (test : Rate (Config G (n+1))) (hb : 0 ≤ b)
    (h : ∀ K (r : Row G F k n), |test (nextK K r (blank k)) - test K| ≤ b * debt K r.2) :
    |(oldStep w A d).E test - (oldPins A d).E test| ≤ b * budget G k d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (debt_row A d w) hb)
  rw [oldStep,oldPins_join,old_row,← Dist.sub,← Dist.left]
  apply le_trans (Dist.abs_le _ _)
  apply Dist.mono
  intro K
  rw [← Dist.left]
  have he := ((rowLaw w n).abs_le (fun r => test (nextK K r (blank k)) - test K)).trans
    ((rowLaw w n).mono (h K))
  rwa [Dist.sub,Dist.const] at he

omit [NeZero n] in
theorem frozen_osc (K : Kernel G (n+1)) (r : Row G F k n) :
    Osc (fun z => hsize (frozen (nextK K r z))) (log (Nat.card F)) := by
  intro z z'
  rw [abs_le]
  constructor <;> linarith [(next_frozen_bounds K r z).1,(next_frozen_bounds K r z).2,
    (next_frozen_bounds K r z').1,(next_frozen_bounds K r z').2]

theorem frozen_linear (K : Kernel G (n+1)) (r : Row G F k n) :
    |linearPart (fun z => hsize (frozen (nextK K r z))) -
      exposure r.1 (proj (down K) ∘ r.2)| ≤ 2*k*log (Nat.card F) * debt K r.2 := by
  have hp := group_nn F
  by_cases h : Perfect K r.2
  · simp only [linearPart,frozen_change h,exposure,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (debt_nn _ _)
  have he : |linearPart (fun z => hsize (frozen (nextK K r z)))| ≤ k * log (Nat.card F) := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    have hh := sum_le_sum (s := univ) (fun i _ => frozen_osc K r (tick i) (blank k))
    simpa using hh
  refine (abs_sub _ _).trans ((add_le_add he (exposure_bound _ _)).trans ?_)
  rw [debt,keep h]
  linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp) (drift_nn K r.2)]

end
end ModuleSAT


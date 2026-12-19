module
public import ModuleSAT.Shifted

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

namespace Statement
variable {G F : Type} [AddCommGroup G] [AddCommGroup F] {k : ℕ}

-- The two functions in this formula are explicit in KernelStatement.lean.
def maximum [Finite G] [Finite F] (w : Marks G F k) (t : ℝ) :=
  sSup (J w t '' {μ | fixed w t μ})

theorem maximum_eq [Finite G] [Finite F] (w : Marks G F k) {t : ℝ} (ht : 0 ≤ t) :
    maximum w t = best w t 0 := by
  apply congrArg sSup
  ext s
  constructor
  · rintro ⟨μ,hμ,rfl⟩
    exact ⟨μ,(fixed_iff w ht μ).mp hμ,(J_eq w μ ((fixed_iff w ht μ).mp hμ)).symm⟩
  rintro ⟨μ,hμ,rfl⟩
  exact ⟨μ,(fixed_iff w ht μ).mpr hμ,J_eq w μ hμ⟩

variable [Fintype G] [Fintype F] (p : Dist (G →+ F)) (q : Dist F) (k : ℕ)

def H (z : G) := AddSubgroup.closure {y | ∃ (a : Mark G F k) (b : F),
  0 < iid p k a ∧ 0 < q b ∧ y = b - ∑ j, a j z}

def D (A : AddSubgroup F) (t : ℝ) := t * log (Nat.card A) + maximum (iid p k) t -
  maximum ((iid p k).image (fun a i => (QuotientAddGroup.mk' A).comp (a i))) t

def threshold := sSup {t : ℝ | 0 ≤ t ∧ ∃ z, D p k (H p q k z) t = 0}

def probability (n : ℕ) [NeZero n] (m : ℕ) :=
  (sampleLaw (iid p k) n m).E fun Z => chance (iid q m) fun b =>
    ∃ x : Fin n → G, ∀ e, ∑ i, (Z e).1 i (x ((Z e).2 i)) = b e

theorem probability_eq (n : ℕ) [NeZero n] (m : ℕ) :
    probability p q k n m = satProb p q k n m := by
  unfold probability satProb rhsSuccess
  simp only [funext_iff,mat_apply];rfl

theorem threshold_eq : threshold p q k = critical p q k := by
  apply congrArg sSup
  ext t
  by_cases ht : 0 ≤ t
  · simp only [feasibleRates,Set.mem_ofPred_eq,D,maximum_eq _ ht];rfl
  simp [feasibleRates,ht]

theorem constant_case {z : G} (h : H p q k z = ⊥) (n : ℕ) [NeZero n] (m : ℕ) :
    probability p q k n m = 1 := by rw [probability_eq];exact always_solved h m

/-- The window at equality is excluded. No uniformity of p or q is required. -/
theorem sharp (hk : 3 ≤ k) (hc : ∀ z, H p q k z ≠ ⊥) :
    threshold p q k ∈ Set.Icc (0:ℝ) (log (Nat.card G) / log 2) ∧
    (0 < threshold p q k ↔ ∃ z, ∃ K : AddSubgroup G, ∃ A,
      (∀ a, 0 < p a → K.map a = A) ∧ H p q k z ≤ A) ∧
    ∀ (M : ℕ → ℕ) (t : ℝ), Tendsto (fun n => (M n:ℝ)/n) atTop (𝓝 t) →
      (t < threshold p q k → Tendsto (fun n => probability p q k (n+1) (M n)) atTop (𝓝 1)) ∧
      (threshold p q k < t → Tendsto (fun n => probability p q k (n+1) (M n)) atTop (𝓝 0)) := by
  change ∀ z, targets p q k z ≠ ⊥ at hc
  simp only [threshold_eq,probability_eq]
  refine ⟨⟨(critical_mem hc).1,rate_bound hc (critical_mem hc)⟩,?_,
    fun _ _ h => ⟨below_threshold hc hk h,above_threshold hc hk h⟩⟩
  rw [critical_positive hc hk]
  exact ⟨by rintro ⟨z,A,⟨K,hK⟩,h⟩;exact ⟨z,K,A,hK,h⟩,
    by rintro ⟨z,K,A,hK,h⟩;exact ⟨z,A,⟨K,hK⟩,h⟩⟩
end Statement

end
end ModuleSAT


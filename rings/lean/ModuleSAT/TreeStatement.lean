module
public import ModuleSAT.AboveWindow
public import ModuleSAT.Statement

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

namespace Statement
variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  (p : Dist (G →+ F)) (q : Dist F) (k : ℕ)

/-- Sample ordered rows with replacement on exactly v labels. Keep the
    minimally inconsistent systems using every label. -/
def weight (l : ℕ) :=
  let v := (k-1)*l+1
  let L := iid (((iid p k).prod (iid (Dist.uniform (Fin v)) k)).prod q) l
  let fits (B : Instance G F k v l) (T : Finset (Fin l)) :=
    ∃ x : Fin v → G, ∀ e ∈ T, ∑ i, (B e).1.1 i (x ((B e).1.2 i)) = (B e).2
  (v:ℝ)^(k*l) * chance L (fun B =>
    (¬fits B univ ∧ ∀ T, T ⊂ univ → fits B T) ∧
    (univ.biUnion (fun e => univ.image (B e).1.2)).card = v) / v.factorial

theorem weight_eq (l : ℕ) : weight p q k l = intensity (iid p k) q l := by
  unfold intensity templateMass hitRate pattern
  rw [card_univ,Fintype.card_fin];rfl

/-- First tests at most 2|G| passes of TreeDP from Grammar.lean. -/
theorem finite_test (hk : 2 ≤ k) :
    (∃ l, First p q k l) ↔ ¬∃ z, ∃ K : AddSubgroup G, ∃ A,
      (∀ a, 0 < p a → K.map a = A) ∧ H p q k z ≤ A := by
  rw [first_iff hk]
  exact not_congr ⟨by rintro ⟨z,A,⟨K,hK⟩,h⟩;exact ⟨z,K,A,hK,h⟩,
    by rintro ⟨z,K,A,hK,h⟩;exact ⟨z,A,⟨K,hK⟩,h⟩⟩

theorem sublinear (hk : 2 ≤ k) {l : ℕ} (h : First p q k l) :
    (0 < l ∧ l < (k+1)^(2 * Fintype.card G)) ∧ 0 < weight p q k l ∧
    (l = 1 → ∀ m, Tendsto (fun n => probability p q k (n+1) m) atTop
      (𝓝 ((1 - weight p q k l)^m))) ∧
    ∀ M : ℕ → ℕ, let r := fun n => M n / ((n:ℝ)+1)^(1 - 1/(l:ℝ))
    (2 ≤ l → ∀ c : ℝ, Tendsto r atTop (𝓝 c) →
      Tendsto (fun n => probability p q k (n+1) (M n)) atTop
        (𝓝 (exp (-(c^l/l.factorial * weight p q k l))))) ∧
    (Tendsto r atTop atTop → Tendsto (fun n => probability p q k (n+1) (M n)) atTop (𝓝 0)) := by
  simp only [weight_eq,probability_eq]
  refine ⟨h.bounds,h.intensity_pos hk,?_,fun M => ⟨fun hl _ hc => h.window hk hl hc,?_⟩⟩
  · rintro rfl
    exact h.single hk
  intro hm
  by_cases hl : l = 1
  · subst l
    exact h.single_above hk (tendsto_natCast_atTop_iff (R := ℝ) |>.mp (by simpa using hm))
  exact h.above hk (by have := h.bounds.1;omega) hm

end Statement

end
end ModuleSAT


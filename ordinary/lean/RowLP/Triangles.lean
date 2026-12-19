module

public import RowLP.Rows

@[expose] public section

/-! One constraint imposed by the older partition formulation. -/

namespace RowLP.Separation
open MultiView.Many Finset
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def majority (a b c : V) (B : Finset V) : Prop :=
  (a ∈ B ∧ b ∈ B) ∨ (a ∈ B ∧ c ∈ B) ∨ (b ∈ B ∧ c ∈ B)
instance (a b c : V) (B : Finset V) : Decidable (majority a b c B) := by
  unfold majority
  infer_instance

def hit (a b c : V) (y e : Tuple V I) : ℕ :=
  if (e a = y a ∧ e b = y b) ∨ (e a = y a ∧ e c = y c) ∨ (e b = y b ∧ e c = y c)
    then 1 else 0

omit [Fintype V] [LinearOrder V] in
theorem unique_block {P : Part V} (h : Split P) {a b c : V} {B C : Finset V}
    (hB : B ∈ P) (hC : C ∈ P) (hb : majority a b c B) (hc : majority a b c C) :
    B = C := by
  have aux (v : V) (hv : v ∈ B) (h' : v ∈ C) := h.unique B hB C hC v hv h'
  rcases hb with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases hc with ⟨h3,h4⟩|⟨h3,h4⟩|⟨h3,h4⟩ <;>
    first | exact aux _ h1 h3 | exact aux _ h1 h4 | exact aux _ h2 h3 | exact aux _ h2 h4

theorem triangle {z : Tuple V I → ℝ} (hz : Feasible z) (a b c : V) (y : Tuple V I) :
    (∑ e, z e * (hit a b c y e:ℝ)) ≤ 1 := by
  obtain ⟨π,h⟩ := hz.mixtures y
  let F (B : Finset V) := if majority a b c B then (1:ℝ) else 0
  have h0 : F ∅ = 0 := by simp [F,majority]
  have he (e : Tuple V I) : (hit a b c y e:ℝ) = F (agreement y e) := by
    simp [F,majority,hit,agreement]
  simp_rw [he]
  apply h.bound F h0
  intro P hp
  by_cases hex : ∃ B ∈ P, majority a b c B
  · obtain ⟨B,hB,hb⟩ := hex
    rw [sum_eq_single_of_mem B hB]
    · simp [F,hb]
    · intro C hC hn
      exact ite_eq_right (fun hc => hn (unique_block hp hC hB hc hb))
  · push Not at hex
    rw [sum_eq_zero (fun C hC => show F C = 0 from ite_eq_right (hex C hC))]
    exact zero_le_one

theorem total {z : Tuple V I → ℝ} (h : Rows z) (v : V) :
    ∑ e, z e = (Fintype.card I:ℝ) := by
  calc
    _ = ∑ i : I, ∑ e, if e v = i then z e else 0 := by rw [sum_comm]; simp
    _ = _ := by simp [h.rows]

end
end RowLP.Separation

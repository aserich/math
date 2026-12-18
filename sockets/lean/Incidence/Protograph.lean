module
public import Sockets.EntropyStatement

@[expose] public section
open Sockets.Statement Sockets.Statement.Typed Filter Topology
noncomputable section
namespace Sockets.Protograph

variable {k d m : ℕ} {Y A : Type} [DecidableEq Y] [Fintype A]

def fairBit : Prob Bool :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩

/-- Each incidence contributes separately, including parallel incidences. -/
def parity (w : Fin k → Fin m) (r : Fin m) (x : Fin k → Bool) : Bool :=
  decide (((∑ i, if w i = r ∧ x i = true then 1 else 0 : ℕ) % 2) = 1)

/-- The reference measure on syndromes is fair. -/
def checkRatio (w : Fin k → Fin m) (r : Fin m) (y : Bool) (x : Fin k → Bool) : ℝ :=
  if y = parity w r x then 2 else 0

/-- Average over public matchings and observed syndromes, in nats per bit.
    Set tag = id for a random lift. General tags give the multi-edge-type case.
    A puncture is a local likelihood identically one. No symmetry is needed. -/
theorem parity_selection [NeZero d] (v : Fin k → Fin d) (w : Fin k → Fin m)
    (tag : Fin k → Y) (α : Fin d → Prob A) (U : Fin d → A → Bool → ℝ)
    (hU : ∀ i a x, 0 ≤ U i a x) (hu : ∀ i x, ∑ a, α i a * U i a x = 1) :
    let p := fun _ : Fin d => fairBit
    let L := fun i => channel (α i) (U i)
    let W := fun r => channel fairBit (checkRatio w r)
    ∃ μ, stationary p v w tag L W 1 μ ∧
      (∀ ν, stationary p v w tag L W 1 ν →
        uncertainty p v w tag L W 1 ν ≤ uncertainty p v w tag L W 1 μ) ∧
      Tendsto (posterior p v tag L W) atTop (𝓝 (uncertainty p v w tag L W 1 μ)) := by
  have hn : ∀ r y z, 0 ≤ checkRatio w r y z := by
    intro r y z
    unfold checkRatio
    split <;> norm_num
  have ht : ∀ r z, ∑ y, fairBit y * checkRatio w r y z = 1 := by
    intro r z
    have mass (y : Bool) : fairBit y = 1 / 2 := rfl
    cases he : parity w r z <;> norm_num [checkRatio, he, mass, Fintype.sum_bool]
  have own : ∀ r y x z, (∀ j, w j = r → x j = z j) →
      checkRatio w r y x = checkRatio w r y z := by
    intro r y x z h
    have eq : parity w r x = parity w r z := by
      have e : (∑ i, if w i = r ∧ x i = true then 1 else 0 : ℕ) =
          ∑ i, if w i = r ∧ z i = true then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : w i = r
        · rw [h i hi]
        · simp [hi]
      simp only [parity, e]
    simp only [checkRatio, eq]
  obtain ⟨C, hC, _, hlim⟩ :=
    conditional_selection (fun _ => fairBit) v w tag α (fun _ => fairBit)
      U (checkRatio w) hU hu hn ht own
  obtain ⟨μ, hμ, eq, hmax⟩ := hC 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨μ, hμ, fun ν hν => (hmax ν hν).trans_eq eq.symm, eq.symm ▸ hlim⟩

end Sockets.Protograph
end

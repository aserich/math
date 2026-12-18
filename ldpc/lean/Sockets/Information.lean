module
public import Sockets.TypedInfo

@[expose] public section
namespace Sockets.Statement.Typed
open Real MeasureTheory Filter Topology
noncomputable section

variable {Q Y A R X : Type} [Fintype Q] [Fintype X] [DecidableEq Y] [Fintype A] [Fintype R]
  {k d m : ℕ} (p : Fin d → Prob Q) (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
  (L : Fin d → Obs Q) (W : Fin m → Obs (Fin k → Q))

def given (q : X → ℝ) (D : Obs X) := ∑ x, q x * D fun u => u x * log (u x)
def info (q : X → ℝ) (D : Obs X) :=
  ∑ x, q x * D fun u => u x * (log (u x) - log (∑ z, q z * u z))
def conditional :=
  ((∑ a, given (p a) (L a)) + ∑ r, given
    (fun z => ∏ i, Statement.route tag i fun j => p (v j) (z i)) (W r)) / d

/-- Average the conditional mutual information over the observed design. -/
def information (n : ℕ) : ℝ := by
  classical
  let G := {e : Equiv.Perm (Fin n × Fin k) // ∀ x, tag (e x).2 = tag x.2}
  letI : Fintype G := Fintype.ofFinite G
  let D := allOf fun i f => L i fun u => f fun z : Fin d → Q => u (z i)
  exact (∑ e : G, (Fintype.card G:ℝ)⁻¹ * info
    (fun z : Fin n → Fin d → Q => ∏ i, independent p (z i))
    (fun f => allOf (fun i => fun h => D fun u => h fun z => u (z i)) fun a =>
      allOf (fun r => fun h => allOf W fun u => h fun z => u fun j =>
        let y := e.val (r,j); z y.1 (v y.2)) fun b => f (a*b))) / n / d

theorem information_limit [Nonempty Q] [NeZero d] (α : Fin d → Prob A) (ρ : Fin m → Prob R)
    (U : Fin d → A → Q → ℝ) (K : Fin m → R → (Fin k → Q) → ℝ)
    (hU : ∀ i a x, 0 ≤ U i a x) (hu : ∀ i x, ∑ a, α i a * U i a x = 1)
    (hK : ∀ r y z, 0 ≤ K r y z) (hk : ∀ r z, ∑ y, ρ r y * K r y z = 1)
    (own : ∀ r y x z, (∀ j, w j = r → x j = z j) → K r y x = K r y z) :
    let L := fun i => channel (α i) (U i)
    let W := fun r => channel (ρ r) (K r)
    ∃ c, (∃ μ, stationary p v w tag L W 1 μ ∧ bethe p v w tag L W 1 μ = c ∧
      ∀ ν, stationary p v w tag L W 1 ν → bethe p v w tag L W 1 ν ≤ c) ∧
      Tendsto (data p v tag L W) atTop (𝓝 c) ∧
      Tendsto (information p v tag L W) atTop (𝓝 (conditional p v tag L W - c)) := by
  obtain ⟨b,h⟩ := Profile.finite p v w tag (α := α) (ρ := ρ) hU hu hK hk own
  unfold stationary bethe data graph information site messages allOf
  simp only [product_eq_tensor]
  exact h.information_bound

end
end Sockets.Statement.Typed

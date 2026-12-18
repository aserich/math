module
public import Sockets.EntropyBridge

@[expose] public section
namespace Sockets.Statement.Typed
open Real MeasureTheory Filter Topology
noncomputable section

/- Read with Statement.lean and Typed.lean. The only score here is
   Shannon entropy. Sites use all incident messages. Cavity laws omit the port on which the message is sent. -/
variable {Q Y A R X : Type} [Fintype Q] [Fintype X] [DecidableEq Y] [Fintype A] [Fintype R]
  {k d m : ℕ} (p : Fin d → Prob Q) (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
  (L : Fin d → Obs Q) (W : Fin m → Obs (Fin k → Q)) (t : ℝ) (μ : Fin k → Law Q)

def shannon (q : Prob X) := -∑ i, q i * log (q i)
def correlation (q : Prob (Fin k → Q)) :=
  (∑ i, shannon (project (fun z => z i) q)) - shannon q

def uncertainty :=
  ((∑ a, site (L a) (messages v w tag W t μ a) (test (p a) shannon)) -
    t * ∑ r, W r fun u => product (fun i => mean (μ i)) fun q =>
      test (rows q) correlation u) / d

/-- Average over the observed wiring and over all observations with
    their true joint probability. Each batch contains d variables. -/
def posterior (n : ℕ) : ℝ := by
  classical
  let G := {e : Equiv.Perm (Fin n × Fin k) // ∀ x, tag (e x).2 = tag x.2}
  letI : Fintype G := Fintype.ofFinite G
  let D := allOf fun i f => L i fun u => f fun z : Fin d → Q => u (z i)
  let r := rows fun _ : Fin n => rows p
  exact (∑ e : G, (Fintype.card G:ℝ)⁻¹ *
    (allOf (fun i => fun h => D fun u => h fun z => u (z i)) fun a =>
      allOf (fun i => fun h => allOf W fun u => h fun z => u fun j =>
        let y := e.val (i,j); z y.1 (v y.2)) fun b => test r shannon (a*b))) / n / d

theorem conditional_selection [Nonempty Q] [NeZero d] (α : Fin d → Prob A) (ρ : Fin m → Prob R)
    (U : Fin d → A → Q → ℝ) (K : Fin m → R → (Fin k → Q) → ℝ)
    (hU : ∀ i a x, 0 ≤ U i a x) (hu : ∀ i x, ∑ a, α i a * U i a x = 1)
    (hK : ∀ r y z, 0 ≤ K r y z) (hk : ∀ r z, ∑ y, ρ r y * K r y z = 1)
    (own : ∀ r y x z, (∀ j, w j = r → x j = z j) → K r y x = K r y z) :
    let L := fun i => channel (α i) (U i)
    let W := fun r => channel (ρ r) (K r)
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ μ, stationary p v w tag L W t μ ∧
      uncertainty p v w tag L W t μ = C t ∧
      ∀ ν, stationary p v w tag L W t ν → uncertainty p v w tag L W t ν ≤ C t) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) ∧ Tendsto (posterior p v tag L W) atTop (𝓝 (C 1)) := by
  obtain ⟨b,h⟩ := Profile.finite p v w tag (α := α) (ρ := ρ) hU hu hK hk own
  unfold stationary uncertainty posterior site messages allOf
  simp only [product_eq_tensor]
  exact h.direct_limit

end
end Sockets.Statement.Typed

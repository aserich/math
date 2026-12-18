module
public import Sockets.TypedBoundary

@[expose] public section
namespace Sockets.Statement.Typed
open Real MeasureTheory Filter Topology
noncomputable section

/- Read with Statement.lean for product, channel, allOf, test, site and graph.
   A batch has d variables, m factors and k ports on each side. Variable port
   j belongs to v j. Factor port j belongs to w j. Equal tags can be matched. -/
variable {Q Y A R : Type} [Fintype Q] [DecidableEq Y] [Fintype A] [Fintype R] {k d m : ℕ}
variable (p : Fin d → Prob Q) (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
  (L : Fin d → Obs Q) (W : Fin m → Obs (Fin k → Q)) (t : ℝ) (μ : Fin k → Law Q)

def rows (p : Fin d → Prob Q) : Prob (Fin d → Q) :=
  ⟨independent p,fun z => Finset.prod_nonneg fun i _ => (p i).2.1 (z i),by
    unfold independent; rw [← Fintype.prod_sum]; simp⟩
def data (n : ℕ) :=
  graph (rows p) (fun j z => z (v j)) tag
    (allOf fun i f => L i fun a => f fun z => a (z i)) (allOf W) n / d

def messages (a : Fin d) (j : Fin k) : Obs Q :=
  if a = v j then fun f => Statement.route tag j fun i =>
    (1-t) * f 1 + t * product (fun l => mean (μ l)) fun q => W (w i) fun u =>
      f fun x => ∑ z, independent (Function.update q i (atom x)) z * u z
  else fun f => f 1

def stationary := ∀ i f, Continuous f → mean (μ i) f = Statement.route tag i fun j =>
  let a := v j
  site (L a) (Function.update (messages v w tag W t μ a) j (fun h => h 1)) (test (p a) f)

def bethe :=
  ((∑ a, divergence (p a) (site (L a) (messages v w tag W t μ a))) -
    t * ∑ r, (((Finset.univ.filter fun i => w i = r).card:ℝ)-1) *
      product (fun i => mean (μ i)) (fun q => divergence (independent q) (W r))) / d

/-- Rational proportions. Repeat a type as many times as it occurs in one batch.
    W r ignores positions owned by other factors. References are α and ρ.
    The limit is per variable, along all n copies of the batch. -/
theorem sockets [Nonempty Q] [NeZero d] (α : Fin d → Prob A) (ρ : Fin m → Prob R)
    (U : Fin d → A → Q → ℝ) (K : Fin m → R → (Fin k → Q) → ℝ)
    (hU : ∀ i a x, 0 ≤ U i a x) (hu : ∀ i x, ∑ a, α i a * U i a x = 1)
    (hK : ∀ r y z, 0 ≤ K r y z) (hk : ∀ r z, ∑ y, ρ r y * K r y z = 1)
    (own : ∀ r y x z, (∀ j, w j = r → x j = z j) → K r y x = K r y z) :
    let L := fun i => channel (α i) (U i)
    let W := fun r => channel (ρ r) (K r)
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ μ, stationary p v w tag L W t μ ∧
      bethe p v w tag L W t μ = C t ∧
      ∀ ν, stationary p v w tag L W t ν → bethe p v w tag L W t ν ≤ C t) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) ∧ Tendsto (data p v tag L W) atTop (𝓝 (C 1)) := by
  obtain ⟨b,h⟩ := Profile.finite p v w tag (α := α) (ρ := ρ) hU hu hK hk own
  unfold stationary bethe data graph site messages allOf
  simp only [product_eq_tensor]
  exact h.boundary

end
end Sockets.Statement.Typed

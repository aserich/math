module
public import Sockets.Lift

@[expose] public section
namespace Sockets.Statement.Typed
open Real MeasureTheory Filter Topology
noncomputable section

variable {Q A R : Type} [Fintype Q] [Fintype A] [Fintype R] [Nonempty A] [Nonempty R]
  {k d m : ℕ} (p : Fin d → Prob Q) (v : Fin k → Fin d) (w : Fin k → Fin m)
  (L : Fin d → Obs Q) (W : Fin m → Obs (Fin k → Q))

/-- The expected conditional entropy on a random lift. The independent
    permutations rewire the k base edges between the n copies. -/
def lifted (n : ℕ) : ℝ := by
  classical
  let D := allOf fun i f => L i fun u => f fun z : Fin d → Q => u (z i)
  let r := rows fun _ : Fin n => rows p
  let h := (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹
  exact (∑ σ : Fin k → Equiv.Perm (Fin n), (∏ _ : Fin k, h) *
    (allOf (fun i => fun f => D fun u => f fun z => u (z i)) fun a =>
      allOf (fun i => fun f => allOf W fun u => f fun z =>
        u fun j => z (σ j i) (v j)) fun b => test r shannon (a*b))) / n / d

theorem lifted_eq (n : ℕ) : lifted p v L W n = posterior p v id L W n := by
  let D := allOf fun i f => L i fun u => f fun z : Fin d → Q => u (z i)
  let r := rows fun _ : Fin n => rows p
  let f := fun e : LiftDesign n k =>
    allOf (fun i => fun g => D fun u => g fun z => u (z i)) fun a =>
      allOf (fun i => fun g => allOf W fun u => g fun z => u fun j =>
        let y := e.val (i,j); z y.1 (v y.2)) fun b => test r shannon (a*b)
  exact congrArg (fun x : ℝ => x / n / d) (iid_lift f)

/-- A finite bipartite base multigraph. Edge j joins variable v j and
    factor w j. Each fixed point uses the cavity law for that same edge. -/
theorem random_lift [Nonempty Q] [NeZero d] (U : Fin d → Q → Prob A) (K : Fin m → (Fin k → Q) → Prob R)
    (own : ∀ i x z, (∀ j, w j = i → x j = z j) → K i x = K i z) :
    let L := fun i => experiment (U i)
    let W := fun r => experiment (K r)
    ∃ μ, stationary p v w id L W 1 μ ∧
      (∀ ν, stationary p v w id L W 1 ν →
        uncertainty p v w id L W 1 ν ≤ uncertainty p v w id L W 1 μ) ∧
      Tendsto (lifted p v L W) atTop (𝓝 (uncertainty p v w id L W 1 μ)) := by
  obtain ⟨C,hC,_,hl⟩ := kernels p v w id U K own
  obtain ⟨μ,hm,hv,hb⟩ := hC 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨μ,hm,fun ν hν => (hb ν hν).trans_eq hv.symm,?_⟩
  rw [hv,funext (lifted_eq _ _ _ _)]
  exact hl

end
end Sockets.Statement.Typed

module
public import UE.SimpleLimit

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

namespace Statement
open scoped Classical
variable {n m k q l : ℕ}

/-- A predicate is its set of accepted words, with a unique completion in each slot. -/
def ueRule (S : Finset (Fin k → Fin q)) := ∀ j x, ∃! a, Function.update x j a ∈ S
abbrev Tests (q k : ℕ) := {S : Finset (Fin k → Fin q) // ueRule S}

abbrev Edges (n k : ℕ) := {e : Finset (Fin n) // e.card = k}
abbrev Graphs (n m k : ℕ) := {G : Finset (Edges n k) // G.card = m}

def listOf {V : Type} {r : ℕ} (S : {S : Finset V // S.card = r}) : Fin r → V :=
  fun i => (Fintype.equivOfCardEq (α := Fin r) (β := S.val)
    (by rw [Fintype.card_coe,S.2,Fintype.card_fin]) i).1

def assignments (G : Graphs n m k) (s : Fin m → Tests q k) :=
  univ.filter (fun z : Fin n → Fin q =>
    ∀ i, z ∘ listOf (listOf G i) ∈ (s i).val)

/-- Uniform simple graph, then independent uniform uniquely extendable predicates. -/
def simple (n m k q : ℕ) (H : Finset (Fin n → Fin q) → Prop) :=
  (∑ G : Graphs n m k, (∑ s : Fin m → Tests q k,
    if H (assignments G s) then (1:ℝ) else 0) / Fintype.card (Fin m → Tests q k)) /
    Fintype.card (Graphs n m k)

theorem read_simple [NeZero q] (H : Finset (Fin n → Fin q) → Prop) :
    simpleMean H m k = simple n m k q H := by
  unfold simpleMean simple
  congr 1
  apply sum_congr rfl
  intro G _
  rw [assess,chance,uniformLaw,Dist.uniform_E]
  congr 1
  apply sum_congr rfl
  intro s _
  have hx : pool (entire q k) (displayRows (arrange (Fin n) k)
      (layout (arrange (Edges n k) m) G), s) = assignments G s := by
    ext z
    simp only [pool,assignments,mem_filter,solves]
    rfl
  rw [hx,mask]

theorem connamacher_molloy (hq : 2 ≤ q) (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : z*(exp z-1)/(exp z-1-z) = k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Nonempty (Tests q k) ∧
    (∀ a : ℝ, 0 ≤ a → a < g k z → ∀ l : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n →
      m ≤ n.choose k ∧ simple n m k q (fun D => ¬(D.Nonempty ∧
        |(D.card:ℝ)*(q:ℝ)^m/(q:ℝ)^n - 1| ≤ ε ∧ averageTV D l ≤ ε)) ≤ δ) ∧
    (∀ a > g k z, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n ≤ (m:ℝ) → m ≤ n.choose k →
      simple n m k q Finset.Nonempty ≤ δ) := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨catalogue_ne,?_,?_⟩
  · intro a h0 ha l
    have h := simple_low q hk hz he h0 ha l hε hδ
    have e (i j) : lowerEvent (A := Fin q) i j l ε = fun D => ¬(D.Nonempty ∧
        |(D.card:ℝ)*(q:ℝ)^j/(q:ℝ)^i - 1| ≤ ε ∧ averageTV D l ≤ ε) := by
      funext D
      simp only [lowerEvent,Fintype.card_fin,averageTV,flatness]
    simpa only [read_simple,e] using h
  · intro a ha
    simpa only [read_simple] using simple_high hq hk hz he ha hδ

end Statement

end
end UE


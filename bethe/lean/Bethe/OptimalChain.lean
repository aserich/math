module
public import Bethe.MarkovReroot

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {T : Tree} {c w a b t W p q : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

variable {v : T.V} {i j : ℕ} {l : List ℕ} {A : Words}
open Numbering (turn turn_back turn_visit)

def pairProbability (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ) (v : T.V) (p : ℝ)
    (i : ℕ) (s j : Bool) :=
  law.real {z | sample T c u v p z [] = s ∧ sample T c u v p z [i] = j}

theorem pair_probability (hc : 0 < c) (hp : UnitProb p) (v : T.V) (i : ℕ) (s j : Bool) :
    pairProbability T c u v p i s j =
      Bethe.mass p s * Bethe.mass (step T c u v i s) j := by
  let d : Coloring := fun l => if l = [] then s else j
  let B : Words := {[],[i]}
  have ha : Closed B := by
    intro l k h
    have hh : l++[k] = [i] := by simpa [B] using h
    have he : l = [] := by simpa using congrArg List.dropLast hh
    simp [he,B]
  have he : {z | sample T c u v p z [] = s ∧ sample T c u v p z [i] = j} =
      pattern T c u v p B d := by
    ext z
    simp [pattern,B,d]
  rw [pairProbability,he,cylinder_law _ _ _ hc _ hp ha d]
  unfold B
  rw [prod_insert (by simp),prod_singleton]
  rfl

/-- For the sampled spins, record the site marginals, optimal edge
couplings, and invariance under re-rooting at a neighbor. -/
def Optimal (T : Tree) (c : ℝ) (x : T.V → ℝ) (u : T.V → ℕ → ℝ) (v : T.V) : Prop :=
  (∀ l, T.visits v l → mean T c u v (x v) l = x (T.arrival v l)) ∧
  ∀ i ∈ T.ports v,
    (∃ ρ : Dist (Bool × Bool), Coupled (x v) (x (T.move v i)) ρ ∧
      edgeTerm c (T.w v i) (x v) (x (T.move v i)) ρ - log (1+T.w v i) =
        K c (T.w v i) (x v) (x (T.move v i)) ∧
      ∀ s j, pairProbability T c u v (x v) i s j = ρ (s,j)) ∧
    law.map (fun z => fun l : T.Vertex v => sample T c u v (x v) z l) =
    law.map (fun z => fun l : T.Vertex v => sample T c u (T.move v i) (x (T.move v i)) z
      (turn i (T.back v i) l))

theorem optimal (hc : 0 < c) (hx : T.Trial c x)
    (hm : ∀ᵐ v ∂T.μ, Matched T c x u v) : ∀ᵐ v ∂T.μ, Optimal T c x u v := by
  filter_upwards [all_sites hc hx hm,hm] with v h hv
  refine ⟨h,fun i hi => ⟨?_,reroot hc hx hi hv⟩⟩
  obtain ⟨ρ,⟨h1,h2,h3⟩,_⟩ := hv.optimal hc hi
  exact ⟨ρ,h1,h2,fun s j => (pair_probability hc (hx.unit hc _) _ _ s j).trans (h3 s j)⟩

/-- Lemma 5 with the actual optimizing chain identified on every
vertex of the component. The product representation of its cylinder
probabilities is cylinder_law. -/
theorem optimizing_chain (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    ∀ᵐ t : ℝ, 0 < t → ∀ x, T.On c t x →
      (∀ᵐ v ∂T.μ, ∀ l, T.visits v l → Optimal T c x (T.msg c x) (T.arrival v l)) ∧
      (∫⁻ v, total T c (T.msg c x) x v ∂T.μ) < ∞ := by
  filter_upwards [summability hc hW hf] with t hs ht x hx
  have hb := ((on_iff ht.le).mp hx).bp hc (T.field_bounded hW ht.le) hf
  have hm : ∀ᵐ v ∂T.μ, Matched T c x (T.msg c x) v :=
    matched (T:=T.field t ht.le) hb hc
  exact ⟨T.ae_arrival (optimal hc hx.trial hm),hs ht x hx⟩

end
end Bethe.Tree.Markov

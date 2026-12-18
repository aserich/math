module
public import OnePool.Shannon

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}
variable {A : Type} [Fintype A] [Nonempty A] {U : Fin d → Bool → Selection.Dist A}
  {v : Fin k → Fin d} {w : Fin k → Fin m}

abbrev Matching (n k : ℕ) := Equiv.Perm (Fin n × Fin k)

/-- All n*k sockets are permuted together. A check is satisfied when
    an even number of ones reaches it, counting repeated incidences. -/
def solutions (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) :
    Finset (Words n d) := by
  classical
  exact univ.filter fun x => ∀ i r,
    (∏ j ∈ atCheck w r, bit (x (σ (i,j)).1 (v (σ (i,j)).2))) = 1

theorem feasible (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) :
    (solutions v w σ).Nonempty := by
  classical
  refine ⟨fun _ _ => false,?_⟩
  unfold solutions
  exact mem_filter.mpr ⟨mem_univ _,fun _ _ => by simp [bit]⟩

def equivMatching (n : ℕ) (tag : Fin k → Unit) :
    Matching n k ≃ Design n tag :=
  ⟨fun σ => ⟨σ,fun _ => rfl⟩,fun e => e.val, fun _ => rfl,fun _ => rfl⟩

theorem all_codes (σ : Matching n k) :
    solutions v w σ = code (ensemble v w U) (equivMatching n _ σ) := by
  classical
  ext x
  rw [← code_iff,solutions,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩

/-- Expected conditional Shannon entropy, in bits per variable. -/
def entropyBits (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) (n : ℕ) :=
  (Selection.Dist.uniform (Matching n k)).E
    (fun σ => conditionalEntropy (lottery (feasible v w σ)) (reports U)) / n / d / log 2

theorem plain_code (n : ℕ) :
    entropyBits v w U n = codeEntropy (ensemble v w U) n / log 2 := by
  let P := ensemble v w U
  let e := equivMatching n P.tag
  let l := (admissible v w U).ready
  have hc := stack_block l.ge fun i : Fin n => l.loc.map (fun x : Words n d => x i)
  have hc' : Chan (stack (observed (n := n) P.model))
      (max (max ((max 2 (Fintype.card A:ℝ))^d) ((max 2 (Fintype.card A:ℝ))^m))
        (Fintype.card (Config Bool d):ℝ) ^ n) := hc.toChan
  have hh (σ : Matching n k) : conditionalEntropy (lottery (feasible v w σ)) (reports U) =
      givenWiring P (e σ) := by
    have hg : stack (observed (n := n) P.model) = kernelTest (reports (n := n) U) :=
      reports_law v w U n
    rw [hg] at hc'
    rw [givenWiring,hg,plain_entropy _ _ hc',
      lottery_same _ (code_nonempty P (e σ)) (all_codes σ)]
  simp only [entropyBits,codeEntropy,hh,wireLaw,shuffle,Selection.Dist.uniform_E]
  rw [Equiv.sum_comp e (givenWiring P),Fintype.card_congr e]


end
end OnePool

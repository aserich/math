import SimpleLimit
import Restricted
import Erasure.Statement
open Selection Sockets Finset Filter Real Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {Y : Type} {n k : ℕ} {tag : Fin k → Y}


open OnePool OnePool.Erasure
variable {d m : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
    {A : Type} [Fintype A] [Nonempty A] (U : Fin d → Bool → Selection.Dist A)

def entropySimple (n : ℕ) :=
  (restricted v w n).E (fun σ => conditionalEntropy (lottery (feasible v w σ)) (reports U))
    / n / d / log 2

theorem entropy_transfer [NeZero d] [NeZero k]
    (hs : ∀ i, ∃ σ : Equiv.Perm A, ∀ x y, U i (!x) y = U i x (σ y))
    {a : ℝ} (ht : Tendsto (entropyBits v w U) atTop (𝓝 a)) :
    Tendsto (entropySimple v w U) atTop (𝓝 a) := by
  let P := ensemble v w U
  have r := binary_channels (U:=U) v w hs
  obtain ⟨x,_,_,_,hl⟩ := code_formula r
  have ha := tendsto_nhds_unique ht ((hl.div_const (log 2)).congr (fun n => (plain_code n).symm))
  rw [ha]
  refine ((code_limit r hl).div_const _).congr' ?_
  filter_upwards [large v w] with n hn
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
  rw [entropySimple,restriction v w n hn.2]
  simp only [hh]
  rfl

theorem bec_simple [NeZero d] [NeZero k] {ε : Fin d → ℝ} (he : ∀ i, ε i ∈ Probability) :
    ∃ x ∈ Probability, (∀ y ∈ Probability, scalar v w ε y ≤ scalar v w ε x) ∧
      Tendsto (entropySimple v w (transmit he)) atTop (𝓝 (scalar v w ε x)) := by
  obtain ⟨x,hx,hm,hl⟩ := OnePool.Erasure.Statement.one_pool v w he
  exact ⟨x,hx,hm,entropy_transfer v w _ (fun i => bec_sym (he i)) hl⟩

end Codes.Simple

module
public import Cycles.Graph
public import Cycles.Density

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real Filter Topology

variable (G : Graph)

abbrev edges (q : ℝ) : Ensemble where
  Ω := Finset G.E
  size := G.n
  pos := G.n_pos
  base A := G.k A * log q
  count A := A.card

theorem exp_weight {q : ℝ} (hq : 0 < q) (t : ℝ) (A : Finset G.E) :
    exp ((G.edges q).energy t A) = q ^ G.k A * (exp t) ^ A.card := by
  change exp ((G.k A : ℝ) * log q + t * A.card) = _
  rw [exp_add, exp_nat_mul, exp_log hq, mul_comm t, exp_nat_mul]

theorem Z_exp {q : ℝ} (hq : 0 < q) (t : ℝ) :
    partition ((G.edges q).energy t) = G.Z q (exp t) := by
  apply Finset.sum_congr rfl
  intro a _
  exact G.exp_weight hq t a

theorem P_exp {q : ℝ} (hq : 0 < q) (t : ℝ) :
    (G.edges q).pressure t = G.P q (exp t) := by
  rw [Ensemble.pressure, G.Z_exp hq]
  rfl

theorem Z_pos {q w : ℝ} (hq : 0 < q) (hw : 0 < w) : 0 < G.Z q w := by
  rw [← exp_log hw, ← G.Z_exp hq]
  exact partition_pos _

def density (q w : ℝ) :=
  (∑ A : Finset G.E, (q ^ G.k A * w ^ A.card / G.Z q w) * A.card) / G.n

open scoped Classical in
def deviation (q w v ε : ℝ) :=
  ∑ A : Finset G.E, (q ^ G.k A * w ^ A.card / G.Z q w) *
    (if ε ≤ |(A.card : ℝ) / G.n - v| then 1 else 0)

theorem density_exp {q : ℝ} (hq : 0 < q) (t : ℝ) :
    (G.edges q).mean t = G.density q (exp t) := by
  unfold Ensemble.mean Ensemble.law Dist.E density
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  change exp ((G.edges q).energy t A) / partition ((G.edges q).energy t) * _ = _
  rw [G.exp_weight hq, G.Z_exp hq]

theorem deviation_exp {q : ℝ} (hq : 0 < q) (t v ε : ℝ) :
    (G.edges q).tail t v ε = G.deviation q (exp t) v ε := by
  unfold Ensemble.tail Ensemble.law Dist.E deviation
  apply Finset.sum_congr rfl
  intro A _
  change exp ((G.edges q).energy t A) / partition ((G.edges q).energy t) * _ = _
  rw [G.exp_weight hq, G.Z_exp hq]

variable {q : ℝ} (hq : 1 < q) {S : ℕ → Graph} {F : ℝ → ℝ}
  (hF : ∀ t, Tendsto (fun j => (S j).P q (exp t)) atTop (𝓝 (F t)))

include hq hF
theorem edge_limit (t : ℝ) :
    Tendsto (fun j => ((S j).edges q).pressure t) atTop (𝓝 (F t)) := by
  simp_rw [P_exp _ (zero_lt_one.trans hq)]
  exact hF t

theorem convex_pressure : ConvexOn ℝ Set.univ F :=
  Ensemble.convex_limit (fun j => (S j).edges q) (edge_limit hq hF)

theorem mean_density {t v : ℝ} (hd : HasDerivAt F v t) :
    Tendsto (fun j => (S j).density q (exp t)) atTop (𝓝 v) := by
  simp_rw [← density_exp _ (zero_lt_one.trans hq)]
  exact Ensemble.mean_limit (fun j => (S j).edges q) (edge_limit hq hF) hd

theorem density_concentration {t v : ℝ} (hd : HasDerivAt F v t)
    (hn : Tendsto (fun j => (S j).n) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => (S j).deviation q (exp t) v ε) atTop (𝓝 0) := by
  simp_rw [← deviation_exp _ (zero_lt_one.trans hq)]
  exact Ensemble.concentration (fun j => (S j).edges q) (edge_limit hq hF) hd hn hε

end
end Cycles.Graph

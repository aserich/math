module
public import Occupy.Admissibility

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

namespace Statement
open scoped Classical

/-- All labelled simple biregular incidence matrices. -/
def regular (n m d k : ℕ) :=
  univ.filter (fun G : Fin n → Fin m → Bool =>
    (∀ i, (univ.filter fun j => G i j = true).card = d) ∧
    (∀ j, (univ.filter fun i => G i j = true).card = k))

def solutions {n m : ℕ} (r : ℕ) (G : Fin n → Fin m → Bool) :=
  ((univ.filter (fun x : Fin n → Bool =>
    ∀ j, (univ.filter fun i => G i j = true ∧ x i = true).card = r)).card : ℝ)

/-- The fraction of graphs for which the solution count passes test p. -/
def probability (r s d n : ℕ) (p : ℝ → Prop) :=
  let U := regular n (d*n/(r+s)) d (r+s)
  ((U.filter (fun G => p (solutions r G))).card : ℝ) / U.card

def sizes (r s d : ℕ) :=
  (atTop : Filter ℕ) ⊓ 𝓟 {n | r+s ∣ d*n ∧ r+s ∣ r*n}

def mass (r s : ℕ) :=
  ((r:ℝ)+s) * log ((r:ℝ)+s) - r * log r - s * log s

def cutoff (r s : ℕ) := 1 / (1 - log ((r+s).choose r) / mass r s)

def entropy (r s d : ℕ) := mass r s / ((r:ℝ)+s) * (1-(d:ℝ)/cutoff r s)

/-- Exact r of k = r+s. The asymptotics are along all admissible sizes. -/
theorem occupation (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) (hd : 2 ≤ d) :
    2 < cutoff r s ∧ cutoff r s < (r:ℝ)+s ∧ (∀ u : ℕ, cutoff r s ≠ u) ∧
    (sizes r s d).NeBot ∧
    (∀ᶠ n in sizes r s d, (regular n (d*n/(r+s)) d (r+s)).Nonempty) ∧
    ((d:ℝ) < cutoff r s → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => probability r s d n
        (fun z => 0 < z ∧ |log z / n - entropy r s d| < ε)) (sizes r s d) (𝓝 1)) ∧
    (cutoff r s < d →
      Tendsto (fun n => probability r s d n (fun z => 0 < z)) (sizes r s d) (𝓝 0)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  exact ⟨P.crit.1, P.crit.2, critical_ne hr hs hk, indices_ne P,
    indices_pass P (p:=fun n m => (graphs n m d (r+s)).Nonempty) (graphs_ne P),
    fun h _ hε => dense_below P h hε, empty_above P⟩

end Statement
end
end Occupy

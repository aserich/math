module
public import Occupy.SimpleMean

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

namespace Statement

def mean (r s d n : ℕ) :=
  let U := regular n (d*n/(r+s)) d (r+s)
  (∑ G ∈ U, solutions r G) / U.card

def averageTest (r s d n : ℕ) (f : ℝ → ℝ) :=
  let U := regular n (d*n/(r+s)) d (r+s)
  (∑ G ∈ U, f (solutions r G / mean r s d n)) / U.card

/-- The first length in a simple incidence graph is 2 (a four-cycle).
    Index i starts at zero and represents length i+2. -/
def rateAt (d k i : ℕ) :=
  (((d:ℝ)-1)*(k-1:ℝ))^(i+2) / (2*((i:ℝ)+2))

def shiftAt (k i : ℕ) := (-1/((k:ℝ)-1))^(i+2)

def testPoisson (d k L : ℕ) (f : ℝ → ℝ) :=
  let a := fun i : Fin L => rateAt d k i.val
  let b := fun i : Fin L => shiftAt k i.val
  ∑' x : Fin L → ℕ,
    (∏ i, exp (-a i) * (a i ^ x i / (x i).factorial)) *
      f (exp (-(∑ i, b i * a i)) * ∏ i, (1+b i) ^ x i)

theorem expected_solutions (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) (hd : 2 ≤ d) :
    Tendsto (fun n => mean r s d n / exp (n * entropy r s d)) (sizes r s d)
      (𝓝 (exp (((d:ℝ)-1)/2) * √(d:ℝ))) :=
  simple_mean ⟨hr,hs,hk,hd⟩

/-- The normalized solution count and the products of independent Poisson
    likelihoods have the same weak limit, tested by all bounded Lipschitz
    functions rescaled to the unit ball. -/
theorem fluctuations (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) (hd : 2 ≤ d)
    (sub : (d:ℝ) < cutoff r s) (f : ℝ → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hl : ∀ x y, |f x - f y| ≤ |x-y|) :
    ∃ z, Tendsto (fun L => testPoisson d (r+s) L f) atTop (𝓝 z) ∧
      Tendsto (fun n => averageTest r s d n f) (sizes r s d) (𝓝 z) := by
  obtain ⟨z,hz,g⟩ := graph_law (r:=r) (s:=s) (d:=d) ⟨hr,hs,hk,hd⟩ sub f hf hl
  refine ⟨z,hz.congr fun L => ?_,g⟩
  have he (i : Fin L) : means d (r+s) 1 L i = rateAt d (r+s) i.val := by
    rw [means,intensity_one,rateAt,show 1+i.val+1=i.val+2 by omega]
    push_cast
    rfl
  have hu (i : Fin L) : signal (r+s) (1+i.val+1) = shiftAt (r+s) i.val := by
    rw [signal,shiftAt,show 1+i.val+1=i.val+2 by omega]
  simp only [finiteLaw,independent,poisson,likelihood,he,hu,testPoisson]

end Statement
end
end Occupy

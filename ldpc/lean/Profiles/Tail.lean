module
public import Profiles.Capacity

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}

theorem eventual_lower {m : Z → ℝ}
    (h : ∀ z, HasSum (μ z) (m z)) (hn : ∀ z i, 0 ≤ μ z i)
    (ht : ∀ i, Tendsto (fun z => μ z i) L (𝓝 (w i)))
    (hw : HasSum w c) (hb : b < c) : ∀ᶠ z in L, b < m z := by
  obtain ⟨s,hs⟩ := (hw.eventually (lt_mem_nhds hb)).exists
  have ha := tendsto_finsetSum s fun i _ => ht i
  filter_upwards [ha.eventually (lt_mem_nhds hs)] with z hz
  exact lt_of_lt_of_le hz (((h z).summable.sum_le_tsum s
    (fun i _ => hn _ i)).trans_eq (h z).tsum_eq)

/-- Coordinate convergence and convergence of one nonnegative majorant's
    sum suffice. The dominating array may itself depend on the index. -/
theorem tails {m s : Z → ℝ}
    (h : ∀ z, HasSum (μ z) (m z)) (g : ∀ z, HasSum (ν z) (s z))
    (hn : ∀ z i, |μ z i| ≤ ν z i)
    (ht : ∀ i, Tendsto (fun z => μ z i) L (𝓝 (w i)))
    (hv : ∀ i, Tendsto (fun z => ν z i) L (𝓝 (v i)))
    (hw : HasSum w c) (hu : HasSum v b)
    (hs : Tendsto s L (𝓝 b)) : Tendsto m L (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    let r := (c-l)/2
    have hu' := eventual_lower (fun z => (g z).add (h z))
      (fun z i => show 0 ≤ ν z i + μ z i by linarith [(abs_le.mp (hn z i)).1])
      (fun i => (hv i).add (ht i)) (hu.add hw) (b := b+c-r) (by unfold r;linarith)
    filter_upwards [hu',hs.eventually (gt_mem_nhds (show b < b+r by unfold r;linarith))] with z h1 h2
    change b+c-r < s z + m z at h1
    change s z < b+r at h2
    unfold r at *
    linarith
  · intro l hl
    let r := (l-c)/2
    have hu' := eventual_lower (fun z => (g z).sub (h z))
      (fun z i => show 0 ≤ ν z i - μ z i by linarith [(abs_le.mp (hn z i)).2])
      (fun i => (hv i).sub (ht i)) (hu.sub hw) (b := b-c-r) (by unfold r;linarith)
    filter_upwards [hu',hs.eventually (gt_mem_nhds (show b < b+r by unfold r;linarith))] with z h1 h2
    change b-c-r < s z - m z at h1
    change s z < b+r at h2
    unfold r at *
    linarith

theorem dominated (hw : Summable w) (h : ∀ i, |v i| ≤ w i) : Summable v :=
  hw.of_norm_bounded fun i => (norm_eq_abs _).trans_le (h i)

theorem weighted_sum {s : Z → ℝ}
    (g : ∀ z, HasSum (ν z) (s z)) (hn : ∀ z i, 0 ≤ ν z i) (hp : ∀ i, 0 ≤ v i)
    (hv : ∀ i, Tendsto (fun z => ν z i) L (𝓝 (v i)))
    (hu : HasSum v b) (hs : Tendsto s L (𝓝 b))
    (ht : ∀ i, Tendsto (fun z => μ z i) L (𝓝 (w i)))
    (hμ : ∀ z i, |μ z i| ≤ c) (hw : ∀ i, |w i| ≤ c) :
    Tendsto (fun z => ∑' i, ν z i * μ z i) L (𝓝 (∑' i, v i * w i)) := by
  have hh (z i) : |ν z i * μ z i| ≤ ν z i * c := by
    rw [abs_mul,abs_of_nonneg (hn z i)]
    exact mul_le_mul_of_nonneg_left (hμ z i) (hn z i)
  have he (i) : |v i * w i| ≤ v i * c := by
    rw [abs_mul,abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hw i) (hp i)
  exact tails (fun z => (dominated ((g z).mul_right c).summable (hh z)).hasSum)
    (fun z => (g z).mul_right c) hh (fun i => (hv i).mul (ht i))
    (fun i => (hv i).mul_const c) (dominated (hu.mul_right c).summable he).hasSum
    (hu.mul_right c) (hs.mul_const c)

end
end Profiles


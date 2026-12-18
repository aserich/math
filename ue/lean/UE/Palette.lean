module
public import UE.Tune

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

namespace Market
variable (d : Market k)

def limitVote := ⌈1/d.γ+d.b⌉₊

def palette : ℕ → Finset ℝ
  | 0 => {0}
  | t+1 => let s := palette t
           s ∪ insert 1 ((s ×ˢ range d.limitVote).image fun (p,j) =>
             clipPrice (p + d.γ*(j - d.b)))

theorem palette_le {i j : ℕ} (h : i ≤ j) : d.palette i ⊆ d.palette j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ t _ ih =>
    rw [palette]
    exact ih.trans subset_union_left

theorem palette_add {t : ℕ} {u : ℝ} (hu : u ∈ d.palette t) (hn : 0 ≤ u) (j : ℕ) :
    clipPrice (u + d.γ*(j - d.b)) ∈ d.palette (t+1) := by
  rw [palette]
  apply mem_union_right
  by_cases hj : j < d.limitVote
  · exact mem_insert_of_mem (mem_image.mpr
      ⟨(u,j),mem_product.mpr ⟨hu,mem_range.mpr hj⟩,rfl⟩)
  have he : 1/d.γ + d.b ≤ (j:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt hj))
  have hs : 1 ≤ u + d.γ*(j-d.b) := by
    linarith only [hn,(div_le_iff₀ d.hg).mp (le_sub_iff_add_le.mpr he)]
  simp [clipPrice,min_eq_right hs]

omit [Fintype V] in
theorem bid_palette (x : Table V m k) (t : ℕ) (v) : d.bid x t v ∈ d.palette t := by
  induction t with
  | zero => simp [bid,palette]
  | succ t ih =>
    rw [bid_succ]
    exact d.palette_add ih (d.bid_mem x _ _).1 _

abbrev Color := Fin d.T → (↥(d.palette d.T) × Bool)

def record (x : Table V m k) (i : Link m k) : d.Color :=
  fun t => (⟨d.bid x t (flat x i),d.palette_le t.isLt.le (d.bid_palette x _ _)⟩,
    decide (d.chosen x t i.1 = i.2))

def weight (c : d.Color) := (∑ t, mask ((c t).2 = true)) / (d.T:ℝ)

theorem weight_nn (c : d.Color) : 0 ≤ d.weight c :=
  div_nonneg (sum_nonneg (fun _ _ => mask_nn _)) (by positivity)

omit [Fintype V] in
theorem weight_record (x : Table V m k) (i : Link m k) :
    d.weight (d.record x i) = (∑ t : Fin d.T, mask (d.chosen x t i.1 = i.2)) / (d.T:ℝ) := by
  simp [weight,record]

omit [Fintype V] in
theorem weight_one (x : Table V m k) (e : Fin m) :
    ∑ j, d.weight (d.record x (e,j)) = 1 := by
  simp only [weight_record,← Finset.sum_div]
  rw [sum_comm]
  simp [mask_def,d.hT.ne']

end Market

end
end UE


module
public import UE.DualCut
public import UE.Prices

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

abbrev Link (m k : ℕ) := Fin m × Fin k
def flat (x : Table V m k) (i : Link m k) := x i.1 i.2

def degree (x : Table V m k) (v : V) := (hist (flat x) v:ℝ)

omit [Fintype V] in
theorem degree_sum (x : Table V m k) (v) : degree x v = ∑ e, (hist (x e) v:ℝ) := by
  simp only [degree,hist_cast,Fintype.sum_prod_type,flat]

structure Market (k : ℕ) where
  hk : 0 < k
  b : ℝ
  hb : b ∈ Set.Icc (0:ℝ) 1
  γ : ℝ
  hg : 0 < γ
  T : ℕ
  hT : 0 < T

namespace Market
variable (d : Market k)

/-- Use the first minimizing position, including at the initial all-zero prices. -/
def pick (u : Fin k → ℝ) : Fin k :=
  (univ.filter (fun i => ∀ j, u i ≤ u j)).min' (by
    obtain ⟨i,hi,h⟩ := univ.exists_min_image u ⟨⟨0,d.hk⟩,mem_univ _⟩
    exact ⟨i,mem_filter.mpr ⟨hi,fun j => h j (mem_univ j)⟩⟩)

theorem pick_le (u : Fin k → ℝ) (i) : u (d.pick u) ≤ u i :=
  (mem_filter.mp (show d.pick u ∈ univ.filter (fun j => ∀ h, u j ≤ u h) by
    unfold pick; exact min'_mem _ _)).2 i

theorem pick_first (u : Fin k → ℝ) (i) (hi : ∀ j, u i ≤ u j) : d.pick u ≤ i :=
  min'_le _ _ (mem_filter.mpr ⟨mem_univ i,hi⟩)

def target (x : Table V m k) (u : V → ℝ) (e : Fin m) :=
  x e (d.pick (u ∘ x e))

def bid (x : Table V m k) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | t+1 => let u := bid x t
           fun v => clipPrice (u v + d.γ * (hist (d.target x u) v - d.b))

def chosen (x : Table V m k) (t : ℕ) (e : Fin m) :=
  d.pick (d.bid x t ∘ x e)

def votes (x : Table V m k) (v : V) (t : ℕ) :=
  (hist (d.target x (d.bid x t)) v:ℝ)

def meanLoad (x : Table V m k) (v : V) := (∑ t ∈ range d.T, d.votes x v t) / d.T

def bill (x : Table V m k) := ∑ v, max (d.meanLoad x v - d.b) 0

def payoff (x : Table V m k) (t : ℕ) :=
  ∑ v, d.bid x t v * (d.votes x v t - d.b)

def regret (x : Table V m k) :=
  (Fintype.card V + d.T*d.γ^2*(∑ v, (degree x v+1)^2)) / (2*d.γ*d.T)

omit [Fintype V] in
theorem bid_succ (x : Table V m k) (t : ℕ) (v) :
    d.bid x (t+1) v = clipPrice (d.bid x t v + d.γ * (d.votes x v t - d.b)) := by
  rw [bid]
  rfl

omit [Fintype V] in
theorem bid_mem (x : Table V m k) (t : ℕ) (v) : d.bid x t v ∈ Set.Icc (0:ℝ) 1 := by
  cases t with
  | zero => simp [bid]
  | succ t => rw [bid_succ];exact clipped _

omit [Fintype V] in
theorem votes_sum (x : Table V m k) (v) (t : ℕ) :
    d.votes x v t = ∑ e, mask (x e (d.chosen x t e) = v) :=
  hist_cast _ _

omit [Fintype V] in
theorem votes_nn (x : Table V m k) (v) (t : ℕ) : 0 ≤ d.votes x v t := Nat.cast_nonneg _

omit [Fintype V] in
theorem votes_le (x : Table V m k) (v) (t : ℕ) : d.votes x v t ≤ degree x v := by
  simp only [votes_sum,degree_sum,hist_cast]
  exact sum_le_sum fun e _ => single_le_sum (f := fun i => mask (x e i = v))
    (fun _ _ => mask_nn _) (mem_univ (d.chosen x t e))

omit [Fintype V] in
theorem votes_total (x : Table V m k) (v) :
    ∑ t ∈ range d.T, d.votes x v t = d.T*d.meanLoad x v := by
  rw [meanLoad,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr d.hT.ne')]

theorem votes_test (x : Table V m k) (t : ℕ) (f : V → ℝ) :
    ∑ v, d.votes x v t * f v = ∑ e, f (x e (d.chosen x t e)) :=
  (hist_counts (d.target x (d.bid x t)) f).symm

theorem payoff_cut (x : Table V m k) (t : ℕ) :
    ∃ r > 0, d.payoff x t ≤ balance x d.b (level (d.bid x t) r) := by
  have he : d.payoff x t = (∑ e, d.bid x t (x e (d.chosen x t e))) -
      d.b * ∑ v, d.bid x t v := by
    rw [← d.votes_test x t (d.bid x t),payoff]
    simp_rw [mul_sub,sum_sub_distrib,mul_comm (d.bid x t _),← Finset.mul_sum]
  rw [he]
  exact dual_cut x _ _ (d.bid_mem x t) _ (fun e => d.pick_le (d.bid x t ∘ x e))

end Market

end
end UE


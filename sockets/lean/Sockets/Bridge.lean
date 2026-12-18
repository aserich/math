module
public import Sockets.Increments

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable {W : Rate (Config Q k)} {V : Fin d → Rate (Config Q k)} {h : ℝ}

variable [Nonempty S]

def BalancedAt (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) [NeZero n]
    (N : ℕ) (b δ ε : ℝ) :=
  ∀ (A : Sheet Q k n), Legal A b → δ*n ≤ (free A).card →
    ∀ r ∈ free A, ∀ z ∈ free A, r ≠ z → ∀ μ,
      ∃ D, (∀ i, Block (D i) b) ∧ H M.factor μ - price μ D ≤
        2 * pinTotal M tag (Function.update A r .live) N - pinTotal M tag A N -
          pinTotal M tag (Function.update (Function.update A r .live) z (.tests D)) N + ε

/-- Two increments at a common base. The mean population need not be
    stable under deletion of a row. -/
theorem Ready.balanced (l : Ready M tag b) (p : Dist Q)
    (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) → N ≤ n →
      BalancedAt M tag n N b δ ε := by
  obtain ⟨C,hC,hc⟩ := phi_cap (roof k b)
  have he' : 0 < ε/4 := by positivity
  filter_upwards [l.inserts hδ hh he' 1,l.inserts hδ hh he' 2,
    l.edge_concentrates hδ hh he' hC.le hc] with n h1 h2 h3 _ N _ hN hn A v hs r hr z hz hrz μ
  have hA : (free A).Nonempty := ⟨r,hr⟩
  obtain ⟨D,hd,hq⟩ := test_witness l.fac μ (gridVec p N (meanLaw M tag hA)) p
  refine ⟨D,hd,?_⟩
  have hx := l.mean_edge v p hA (h3 N hN hn A v hs hA)
  have hy := (abs_le.mp ((h1 N hN).live l v hs hA hr)).1
  have hw := (abs_le.mp ((h2 N hN).pair l v hs hA hr hz hrz hd p)).2
  linarith

end
end Sockets


module
public import Sockets.Neighbors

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
variable [Nonempty S] [NeZero n]

variable [NeZero N] {η s h : ℝ}

theorem Ready.flat (l : Ready M tag b) (hs : 0 < s) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hc : ∀ x ∈ Set.Icc (0:ℝ) (roof k b), phi x ≤ C)
    (hC : 2*C ≤ a*δ^2) (he : 0 < η) (hη : 2*a*(n:ℝ)⁻¹ + 3*η < s)
    (hB : BalancedAt M tag n N b δ η)
    (h0 : ∀ T : Sheet Q k n, Legal T b → liveSet T = ∅ → ∀ ν,
      n*J M (schedule T) ν ≤ pinTotal M tag T N + n*s)
    (v : Legal A b) (hm : B M (schedule A) μ = μ) :
    excess M tag N s a δ A μ ≤ n*s := by
  by_contra! h
  obtain ⟨T,ν,t,hν,hx,hp⟩ := l.peak hs.le ha he v hm h
  have hh := l.excess_bound (a := a) (δ := δ) (N := N) t hc hs.le ν
  have hd : δ*n < (free T).card := wall_slack hδ ha hC
    (by linarith [mul_pos (cast_pos n) hs])
  have hv : liveSet T ≠ ∅ := by
    intro ht
    have hu := h0 T t ht ν
    unfold excess at hx
    linarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) (liveSet T).card),
      wall_nn ha δ n (free T).card]
  exact hη.not_ge (Peak.boundary l ha hδ t hv hd hν hp hB)

omit [NeZero n] [NeZero N] in
theorem Ready.contact (l : Ready M tag b) (p : Dist Q)
    (hs : 0 < s) (hδ : 0 < δ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) → N ≤ n →
      ∀ T : Sheet Q k n, Legal T b → 2*δ*n ≤ (free T).card →
        ∀ ν, B M (schedule T) ν = ν →
          n*J M (schedule T) ν ≤ pinTotal M tag T N + n*(2*s) := by
  obtain ⟨C,hC,hc⟩ := phi_cap (roof k b)
  let a := 2*C/δ^2
  have ha : 0 ≤ a := by unfold a;positivity
  have hu : 2*C ≤ a*δ^2 := (div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).ge
  have he : 0 < s/6 := by positivity
  filter_upwards [l.balanced p hδ hh he,l.base hs,
    reciprocal_small (2*a) (show 0 < s/3 by positivity)]
    with n hb hz hr _ N _ hN hn T t ht ν hν
  have hy := l.flat hs hδ ha hc hu he (by linarith) (hb N hN hn) (hz N) t hν
  rw [excess,wall_zero a ht] at hy
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (live_le T)) hs.le]

end
end Sockets


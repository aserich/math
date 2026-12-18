module
public import Sockets.Growth

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

variable [Fintype S] [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero n]
  {M : Model S Q k} {Ψ : Tests Q k} {α₀ : ℝ} [NeZero N]

variable {h c : ℝ} {U : (Fin k → Trial Q) → Dist S → ℝ}

variable {η θ α γ : ℝ} {D m L : ℕ}

omit [NeZero n] [NeZero N] [DecidableEq Y] in
theorem loss_budget (k s : ℕ) (b : ℝ) (hc : 0 ≤ C) (hg : 0 < γ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (N:ℝ) ≤ α*n →
      losses k n N b C s ≤ 2*γ := by
  let A := 4*(s:ℝ) + 2*(k*C)
  have ha : 0 ≤ A := by unfold A;positivity
  obtain ⟨α,hα,h1,h2⟩ := thin hg ha
  refine ⟨2*α,by positivity,h1,?_⟩
  filter_upwards [enough hg (3*(k:ℝ)^3*(8*roof k b + 2*(k*C)))] with n hn N hN
  have he : N * (A/(n+1:ℝ)) ≤ γ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hN ha,
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)]
  unfold losses
  rw [two_mul γ]
  exact add_le_add he ((div_le_iff₀ (by positivity)).mpr (by linarith))

def GrowthStep (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) [NeZero n]
    (N : ℕ) (δ η c : ℝ) :=
  ∀ I : Finset (Fin n), k ≤ I.card → δ*n ≤ Iᶜ.card → (Iᶜ.card:ℝ) ≤ η*n →
    pinTotal M tag (cold Q k (grown I)) N - pinTotal M tag (cold Q k I) N ≤ c

omit [NeZero n] [NeZero N] in
theorem Ready.steps (l : Ready M tag b) (hΨ : Balanced Ψ)
    (hw : ∀ t ∈ Set.Icc (1-η) 1, ∀ μ,
      insertion M t μ ≤ c+penaltySum Ψ μ (B M (stage Q k t) μ))
    (hη : 0 < η) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ h : ℝ, 0 < h →
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) → (N:ℝ) ≤ α*n →
        GrowthStep M tag n N δ η (c+ε) := by
  obtain ⟨C,hC,hp⟩ := hΨ.bounded M
  let γ := ε*δ/8
  have hg : 0 < γ := by unfold γ;positivity
  obtain ⟨α,hα,h1,hl⟩ := loss_budget k (Fintype.card S) b hC hg
  refine ⟨α,hα,h1,fun h hh => ?_⟩
  have hk : 0 < 2+(k:ℝ) := by positivity
  filter_upwards [l.precise hΨ hδ hh (div_pos hg hk),hl]
    with n hr hs _ N _ hN hN' I hi hz hz'
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hD : 0 < Iᶜ.card := Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hδ (cast_pos n)).trans_le hz)
  obtain ⟨Bf⟩ := buffers_exist hi hD
  let t := ((grown I).card:ℝ)/(n+1:ℝ)
  have ht := level_mem I
  have hx : 1-η ≤ t := by
    have H : 1-t ≤ η := by
      rw [show 1-t = _ from level I,div_le_iff₀ (by positivity)]
      linarith
    linarith
  have lower : δ/2 ≤ 1-t := by
    rw [show 1-t = _ from level I,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hn hδ.le]
  have hu := l.growth hΨ hC hp Bf hz (hr N hN) (t := t) ht rfl (hw t ⟨hx,ht.2⟩)
  rw [mul_div_cancel₀ _ hk.ne'] at hu
  have hv := hs N hN'
  apply le_of_mul_le_mul_left _ ((show 0 < δ/2 by positivity).trans_le lower)
  unfold γ at hu hv
  linarith [mul_le_mul_of_nonneg_right lower he.le,mul_pos he hδ]

end
end Sockets


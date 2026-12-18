module
public import Sockets.Telescope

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

variable [NeZero m] [NeZero L]

omit [NeZero n] [NeZero m] [NeZero L] [NeZero N] [DecidableEq Y] in
theorem window_sizes (k : ℕ) (hθ : 0 < θ) (ht : 2*θ ≤ 1) (hη : η ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ L : ℕ in atTop, ∃ m D : ℕ, NeZero m ∧ k+D ≤ m ∧ m ≤ L ∧ θ*L ≤ m ∧ (m:ℝ) ≤ 2*θ*L ∧
      (η*θ/4)*L ≤ D ∧ (D:ℝ) ≤ η*m := by
  have hp := hη.1
  filter_upwards [ceiling_bounds hθ,ceiling_bounds (show 0 < η*θ/4 by positivity),
    enough (show 0 < θ/2 by positivity) k] with L hm hD hL
  obtain ⟨m,hm,hml,hmr⟩ := hm
  obtain ⟨D,_,hdl,hdr⟩ := hD
  have hd : (D:ℝ) ≤ η*m := by
    linarith [mul_le_mul_of_nonneg_left hml hp.le,show 0 ≤ η*θ*L by positivity]
  refine ⟨m,D,hm,?_,Nat.cast_le.mp (hmr.trans (mul_le_of_le_one_left (by positivity) ht)),
    hml,hmr,hdl,hd⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_right hη.2 (show 0 ≤ θ*L by positivity)]

omit [NeZero n] [NeZero m] [NeZero L] [NeZero N] in
theorem Ready.upper (l : Ready M tag b) (ho : Maximum M (stage Q k 1) c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, density M tag n ≤ c+ε := by
  have hq : 0 < ε/4 := by positivity
  obtain ⟨Ψ,hΨ,η,hη,hw⟩ := close_capacity l.sound ho hq
  have hb := l.nn
  have hu : 0 ≤ 8*roof k b + |c| := by positivity
  obtain ⟨θ,hθ,ht,ht'⟩ := thin (show 0 < ε/2 by positivity) hu
  let δ := η*θ/4
  have hδ : 0 < δ := by have := hη.1;unfold δ;positivity
  obtain ⟨α,hα,hα',hv⟩ := l.steps hΨ hw hη.1 hδ hq
  let h := α*θ/2
  have hh : 0 < h := by unfold h;positivity
  filter_upwards [eventually_positive,window_sizes k hθ ht hη,ceiling_bounds hh,
    limit_subsample hθ (hv h hh)] with L _ hs hN hs'
  obtain ⟨m,D,hm,hmk,hmL,hml,hmr,hdl,hdr⟩ := hs
  obtain ⟨N,hN,hnl,hnr⟩ := hN
  have hn : (N:ℝ) ≤ α*m := by
    unfold h at hnr
    linarith [mul_le_mul_of_nonneg_left hml hα.le]
  have hNm : N ≤ m := Nat.cast_le.mp (hn.trans (mul_le_of_le_one_left (by positivity) hα'))
  have hy : ∀ n : ℕ, ∀ [NeZero n], m ≤ n → n < L →
      GrowthStep M tag n N δ η (c+ε/4+ε/4) := by
    intro n _ hn' hnL
    have hr : (m:ℝ) ≤ n := Nat.cast_le.mpr hn'
    exact hs' n (hml.trans hr) N
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnL.le) hh.le).trans hnl)
      (hn.trans (mul_le_mul_of_nonneg_left hr hα.le))
  have hz := l.telescoping hmk hmL hNm hδ.le hη.1.le hdl hdr hy
  rw [density,div_le_iff₀ (cast_pos L)]
  refine hz.trans ?_
  have hcost : (m:ℝ)*(8*roof k b + |c|) ≤ ε/2*L :=
    (mul_le_mul_of_nonneg_right hmr hu).trans (by
      linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) L)])
  have hDm : (D:ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  linarith [mul_le_mul_of_nonneg_right hDm hb,
    mul_le_mul_of_nonneg_left (neg_le_abs c) (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) he.le]

end
end Sockets


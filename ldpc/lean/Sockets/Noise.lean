module
public import Sockets.Plant

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}
variable {I T : Type} {f g : (S → ℝ) → ℝ}

variable [Fintype S] {p q : Dist S} {c C : ℝ}

/-- Variance over all channel outputs at fixed truth, then averaged in the truth. -/
def Noise (L : Rate S) (C : ℝ) : Prop :=
  ∀ p : Dist S, p.E (fun z => spread (givenAt L z) (evidence p)) ≤ C

theorem log_second (hb : 1 ≤ b) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) b) :
    x * (log x)^2 ≤ (2*b)^2 := by
  rcases hx.1.eq_or_lt with he|hp
  · rw [← he,zero_mul]
    exact sq_nonneg _
  have hr := Real.sqrt_pos.mpr hp
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hr)) hr.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hr.ne',Real.log_sqrt hp.le] at hl
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) hr.le
  rw [Real.log_sqrt hp.le,mul_sub,← sq,Real.sq_sqrt hp.le] at hu
  have ha : |√x * log x| ≤ 2*b :=
    abs_le.mpr ⟨by linarith,by linarith [hx.2]⟩
  have hw := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt hp.le] at hw

theorem Block.log_moment (h : Block L b) (p : Dist S) :
    planted p L (fun v => (evidence p v)^2) ≤ (2*b)^2 :=
  (h.ord (g := fun _ => (2*b)^2) fun _ hv => log_second h.ge (p.bounds hv)).trans_eq
    (h.atom.const _)

theorem Block.noise (h : Block L b) : Noise L ((2*b)^2) := by
  intro p
  have he := h.log_moment p
  rw [h.condition] at he
  exact le_trans (p.mono fun _ => sub_le_self _ (sq_nonneg _)) he

theorem noise_skip : Noise (skipObs (S := S)) 0 := by
  intro p
  simp [spread,givenAt,skipObs,point]

theorem nonzero_at (hv : 0 ≤ v) {z : S} (hz : p z ≠ 0) (hy : v z ≠ 0) :
    p.E v ≠ 0 := by
  have ht := le_total (mul_nonneg p.nn hv) z
  exact ((mul_pos ((p.nn z).lt_of_ne hz.symm) ((hv z).lt_of_ne hy.symm)).trans_le ht).ne'

theorem Block.log_at (s : Block K b) (hu : 0 ≤ u) (hp : p.E u ≠ 0)
    {z : S} (hz : revise p u z ≠ 0) (g : ℝ → ℝ) :
    givenAt K z (fun v => g (evidence p (u*v))) =
      givenAt K z (fun v => g (evidence p u + evidence (revise p u) v)) := by
  apply s.eq
  intro v hv
  dsimp only
  by_cases hy : v z = 0
  · simp [hy]
  rw [mul_left_cancel₀ (nonzero_at (box_nn hv) hz hy) (evidence_add p hu hp v)]

theorem Noise.after (r : Block L a) (s : Block K b) (h : Noise K C) (p : Dist S) :
    p.E (fun z => givenAt L z (fun u =>
      spread (givenAt K z) (fun v => evidence p (u*v)))) ≤ C := by
  rw [r.reverse p (fun z u => spread (givenAt K z) (fun v => evidence p (u*v)))]
  refine le_trans ?_ ((r.plant p).const C).le
  apply r.ord
  intro u hu
  by_cases he : p.E u = 0
  · simp [he]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h (revise p u))) (p.nonneg (box_nn hu))
  apply sum_le_sum
  intro z _
  by_cases hz : revise p u z = 0
  · simp [hz]
  apply le_of_eq
  congr 1
  unfold spread
  dsimp only
  rw [s.log_at (box_nn hu) he hz (fun x => x^2),s.log_at (box_nn hu) he hz (fun x => x)]
  exact (s.given z).spread_shift (evidence (revise p u)) (evidence p u)

theorem Noise.times (r : Block L a) (s : Block K b) (h : Noise L c) (k : Noise K C) :
    Noise (L ⋆ₛ K) (c+C) := by
  intro p
  rw [add_comm]
  have hw := add_le_add (k.after r s p) (h.after s r p)
  rw [← p.add] at hw
  refine le_trans (p.mono fun z => ?_) hw
  simp only [spread,given_times s]
  have hs := (r.given z).tensorize (s.given z) (fun u v => evidence p (u*v))
  unfold spread at hs
  convert hs using 2
  congr 1
  funext v
  simp only [mul_comm v]
end
end Sockets


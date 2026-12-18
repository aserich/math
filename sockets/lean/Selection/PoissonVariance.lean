module
public import Selection.Count

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

variable [Fintype S] {D : ℝ}

theorem Insertion.raw (h : Insertion f a b D) (hf : BTest f) (r : Marked L a b) :
    Insertion (Selection.raw L f) a b D := by
  intro u hu v hv
  rw [raw_translated,← r.raw_sub (hf.growth.translated v) hf.growth]
  apply r.raw_bound ((hf.growth.translated v).sub hf.growth)
  exact fun _ hw => h _ (mul_nonneg hw hu) v hv

theorem Valid.raw_square (r : Valid L b) (hf : BTest f) (u : S → ℝ) (x : ℝ) :
    raw L (fun v => (f v - x)^2) u =
      raw L (fun v => f v ^ 2) u - 2*x*raw L f u + x^2 := by
  have he : (fun v => (f v - x)^2) = fun v => f v ^ 2 - 2*x*f v + x^2 :=
    funext fun _ => by ring
  rw [he,r.raw_add (hf.sq.growth.sub (hf.growth.left _)) (growth_const _),
    r.raw_sub hf.sq.growth (hf.growth.left _),r.raw_left hf.ct,r.raw_const]

def PoisVar (L : Rate S) (a b D : ℝ) := ∀ f : (S → ℝ) → ℝ, BTest f →
  Insertion f a b D → ∀ u, 0 ≤ u →
  raw L (fun v => f v ^ 2) u ≤ (raw L f u)^2 + 2 * D^2 * mass L

theorem Marked.small_variance (r : Marked L a b) (h : mass L ≤ 1) (D : ℝ) :
    PoisVar L a b D := by
  intro f hf hg u hu
  have hh := r.raw_shift_sq hf hg hu
  rw [r.raw_square hf] at hh
  have hm := r.mass_nn
  have hl : mass L + mass L ^ 2 ≤ 2 * mass L := by nlinarith
  linarith [sq_nonneg (raw L f u - f u),mul_le_mul_of_nonneg_left hl (sq_nonneg D)]

theorem add_variance (r : Marked L a b) (s : Marked K a b)
    (h : PoisVar L a b D) (j : PoisVar K a b D) : PoisVar (L+K) a b D := by
  intro f hf hg u hu
  rw [r.raw_rate s.toValid hf.sq.growth,r.raw_rate s.toValid hf.growth,mass_add]
  have hk := hf.raw_test s.toValid
  have hl := r.raw_le (s.raw_growth hf.sq.growth)
    (hk.sq.growth.add (growth_const (2*D^2*mass K))) hu (j f hf hg)
  rw [r.raw_add hk.sq.growth (growth_const _),r.raw_const] at hl
  linarith [h _ hk (hg.raw hf s) _ hu]

theorem many_variance (r : Marked L a b) (h : PoisVar L a b D) (n : ℕ) :
    PoisVar ((n:ℝ) • L) a b D := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_smul]
    exact (Marked.zero r.floor r.ge).small_variance (by simp) D
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul]
    exact add_variance (r.scale (by positivity)) r ih h

/-- Bounded jump variance for arbitrary activity, by superposition of
    small-rate processes. No regularity of f beyond continuity and a bound. -/
theorem Marked.variance (r : Marked L a b) (D : ℝ) : PoisVar L a b D := by
  obtain ⟨n,hn⟩ := exists_nat_gt (mass L)
  have hn' := r.mass_nn.trans_lt hn
  have s := r.scale (inv_nonneg.mpr hn'.le)
  have hm : mass ((n:ℝ)⁻¹ • L) ≤ 1 := by
    rw [mass_smul,← div_eq_inv_mul]
    exact (div_le_one hn').mpr hn.le
  have hh := many_variance s (s.small_variance hm D) n
  rwa [smul_smul,mul_inv_cancel₀ hn'.ne',one_smul] at hh

theorem Marked.conditional_variance (r : Marked L a b) (i : S)
    (hf : BTest f) (h : Insertion f a b D) (u : S → ℝ) (hu : 0 ≤ u) :
    raw (tilt L (fun v => v i)) (fun v => f v ^ 2) u ≤
      (raw (tilt L (fun v => v i)) f u)^2 + 2 * D^2 * (b * mass L) := by
  refine ((r.condition i).variance D f hf h u hu).trans (add_le_add_right ?_ _)
  rw [tilt_mass]
  exact mul_le_mul_of_nonneg_left (r.probe i).2 (by positivity)

end
end Selection


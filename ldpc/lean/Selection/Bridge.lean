module
public import Selection.RefBound

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : Q}

def diffMean (q : Dist (Config Q n)) (c : Q) (F : Config Q n → ℝ) (v : Copies Q n → ℝ) :=
  q.E fun z => F z * (v (actual c z) - v (ideal c))

theorem diff_mod (q : Dist (Config Q n)) (c : Q) (F : Config Q n → ℝ) :
    Moderate (diffMean q c F) :=
  Moderate.average q (F := fun z v => F z * (v (actual c z) - v (ideal c)))
    fun _ => ((mod_coord _).sub (mod_coord _)).left _

theorem diff_second (r : Valid P b) (q : Dist (Config Q n)) (c : Q)
    (F : Config Q n → ℝ) :
    refMean P (fun v => diffMean q c F v ^ 2) =
    q.E fun z => q.E fun y => F z * F y *
      ((exp (gram P (actual c z) (actual c y)) - exp (gram P (actual c z) (ideal c))) -
      (exp (gram P (ideal c) (actual c y)) - exp (gram P (ideal c) (ideal c)))) := by
  let G := fun z (v : Copies Q n → ℝ) => F z * (v (actual c z) - v (ideal c))
  have hg (z) : Moderate (G z) := ((mod_coord _).sub (mod_coord _)).left _
  rw [show (fun v => diffMean q c F v ^ 2) = fun v => (q.E fun z => G z v)^2 from rfl,
    r.ref_second q hg]
  refine q.eq fun z => q.eq fun y => ?_
  have he (v) : G z v * G y v = F z * F y *
      ((v (actual c z) - v (ideal c)) * (v (actual c y) - v (ideal c))) := by
    unfold G
    ring
  have hc : Continuous fun v : Copies Q n → ℝ =>
      (v (actual c z) - v (ideal c)) * (v (actual c y) - v (ideal c)) :=
    ((continuous_apply (actual c z)).sub (continuous_apply (ideal c))).mul
      ((continuous_apply (actual c y)).sub (continuous_apply (ideal c)))
  rw [funext he,r.ref_left hc,ref_pair_diff r]

theorem diff_bound (r : Valid P b) (q : Dist (Config Q n)) (c : Q)
    (hf : ∀ z, |F z| ≤ 1) (hD : ∀ x : Copies Q n, q.E (fun z =>
      |exp (gram P x (actual c z)) - exp (gram P x (ideal c))|) ≤ D) :
    refMean P (fun v => diffMean q c F v ^ 2) ≤ 2*D := by
  rw [diff_second r]
  let d (x : Copies Q n) (y : Config Q n) :=
    exp (gram P x (actual c y)) - exp (gram P x (ideal c))
  have hh (z y : Config Q n) :
      F z * F y * (d (actual c z) y - d (ideal c) y) ≤
      |d (actual c z) y| + |d (ideal c) y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (hf z)).trans (hf y))).trans (abs_sub _ _)
  have he (z) : q.E (fun y => F z * F y * (d (actual c z) y - d (ideal c) y)) ≤ 2*D := by
    refine (q.mono (hh z)).trans ?_
    rw [q.add,two_mul]
    exact add_le_add (hD _) (hD _)
  exact (q.mono he).trans_eq (q.const _)

/-- A second-moment coupling that tests every bounded statistic on the old
    system. It suffices to control the response to a single new observation
    and a pair of independently sampled positions. -/
structure Bridge (P : Rate (Copies Q n)) (q : Dist (Config Q n)) (b B D : ℝ) : Prop where
  valid : Valid P b
  cap : mass P ≤ B
  square : ∀ (c : Q) (F : Config Q n → ℝ), (∀ z, |F z| ≤ 1) →
    refMean P (fun v => diffMean q c F v ^ 2) ≤ D

def bridgeBound (k : ℕ) (b B T d r : ℝ) :=
  2 * (replicaCap b B * gramError k b T d r)

theorem Window.bridge [NeZero n] (H : Window W a b) (hs : s ∈ Set.Icc (0:ℝ) T)
    (l : Valid L b) (u : Valid U b) (q : Dist (Config Q n))
    (hm : mass L + s*k + mass U ≤ B) :
    Bridge (paired W s L U q) q b B (bridgeBound k b B T (fluct W q) (mass U)) := by
  have r := H.pair_valid hs.1 l u q
  exact ⟨r,(paired_mass _ _ _ _ _).trans_le hm,fun c _ hf =>
    diff_bound r q c hf fun x => paired_exp_bound H hs l u q hm x c⟩

theorem Bridge.diff (h : Bridge P q b B D) (c : Q) (hf : ∀ z, |F z| ≤ 1) :
    refMean P (fun v => |diffMean q c F v|) ≤ √D :=
  h.valid.ref_abs (diff_mod _ _ _) (h.square _ _ hf)

theorem Bridge.mix_sq (h : Bridge P q b B D) (p : Dist Q) (hf : ∀ z, |F z| ≤ 1) :
    refMean P (fun v => (p.E fun c => diffMean q c F v)^2) ≤ D :=
  h.valid.ref_square_le p (F := fun c => diffMean q c F) (fun _ => diff_mod _ _ _)
    (fun c => h.square c _ hf)

theorem Bridge.mix (h : Bridge P q b B D) (p : Dist Q) (hf : ∀ z, |F z| ≤ 1) :
    refMean P (fun v => |p.E fun c => diffMean q c F v|) ≤ √D :=
  h.valid.ref_abs (Moderate.average p (F := fun c => diffMean q c F)
    (fun _ => diff_mod _ _ _)) (h.mix_sq p hf)

end
end Selection


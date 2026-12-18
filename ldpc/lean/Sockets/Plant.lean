module
public import Sockets.Block
public import Sockets.Moment

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}
variable {I T : Type} {f g : (S → ℝ) → ℝ}

variable [Fintype S] {p q : Dist S} {c C : ℝ}

def givenAt (L : Rate S) (z : S) : Eval (S → ℝ) :=
  fun f => L fun v => v z * f v

def planted (p : Dist S) (L : Rate S) : Eval (S → ℝ) :=
  fun f => L fun v => p.E v * f v

def revise (p : Dist S) (v : S → ℝ) := posterior p ((p : S → ℝ)*v)

def evidence (p : Dist S) (v : S → ℝ) := log (p.E v)

def condLog (L : Rate S) (p : Dist S) (z : S) := givenAt L z (evidence p)

omit [Fintype S] in
theorem Block.tilt (r : Block L a) (w : (S → ℝ) → ℝ) (hw : L w = 1)
    (hn : ∀ v ∈ box S 0 a, 0 ≤ w v) : Atomic fun f => L fun v => w v * f v := by
  let u := fun v => max (w v) 0
  have he (v) (hv : v ∈ box S 0 a) : u v = w v := max_eq_left (hn v hv)
  have ht := r.atom.tiltBy u (fun _ => le_max_right _ _) ((r.eq he).trans hw)
  have hh (g : (S → ℝ) → ℝ) : L (fun v => w v * g v) = L (fun v => u v * g v) :=
    r.eq fun _ hv => by rw [he _ hv]
  rw [funext hh]
  exact ht

omit [Fintype S] in
theorem Block.given (r : Block L a) (z : S) : Atomic (givenAt L z) :=
  r.tilt _ (r.coord z) fun _ hv => (hv z).1

theorem Block.plant (r : Block L a) (p : Dist S) : Atomic (planted p L) :=
  r.tilt _ (r.mean_lik p) fun _ hv => p.nonneg (box_nn hv)

theorem Block.condition (r : Block L a) (p : Dist S) (f : (S → ℝ) → ℝ) :
    planted p L f = p.E fun z => givenAt L z f := by
  simp only [planted,givenAt,← Dist.right]
  exact r.atom.commute p (fun v z => v z * f v)

theorem Block.reverse (r : Block L a) (p : Dist S) (F : S → (S → ℝ) → ℝ) :
    p.E (fun z => givenAt L z (F z)) =
      planted p L (fun v => (revise p v).E (fun z => F z v)) := by
  unfold planted givenAt
  rw [← r.atom.commute p (fun v z => v z * F z v)]
  exact r.eq fun _ hv => (post_E_mul p (box_nn hv) _).symm

theorem Chan.planted_log (r : Chan L a) (p : Dist S) :
    planted p L (evidence p) = gain L p := (r.information p).symm

theorem Block.avg_log (r : Block L a) (p : Dist S) :
    p.E (condLog L p) = gain L p :=
  (r.condition p (evidence p)).symm.trans (r.planted_log p)

theorem Block.post (r : Block L a) (p : Dist S) {F : Dist S → ℝ} (hf : Continuous F) :
    av (out p L) F = planted p L (fun v => F (revise p v)) := by
  rw [r.out_test p hf]
  exact r.eq fun _ hu => weighted_eq p F (mul_nonneg p.nn (box_nn hu))

omit [Fintype S] in
theorem given_times (r : Block K b) (L : Rate S) (z : S) (f : (S → ℝ) → ℝ) :
    givenAt (L ⋆ₛ K) z f = givenAt L z (fun u => givenAt K z fun v => f (u*v)) := by
  simp only [givenAt,together,Pi.mul_apply,mul_assoc,← r.atom.left]

theorem plant_times (r : Block L a) (s : Block K b) (p : Dist S) (f : (S → ℝ) → ℝ) :
    planted p (L ⋆ₛ K) f = planted p L fun u => planted (revise p u) K fun v => f (u*v) := by
  simp only [planted,together,← s.atom.left]
  apply r.eq
  intro u hu
  exact congrArg K (funext fun v => by rw [← mul_assoc,revise,post_E_mul p (box_nn hu)];rfl)

theorem evidence_add (p : Dist S) (hu : 0 ≤ u) (hp : p.E u ≠ 0) (v : S → ℝ) :
    (revise p u).E v * evidence p (u*v) =
      (revise p u).E v * (evidence p u + evidence (revise p u) v) := by
  by_cases hv : (revise p u).E v = 0
  · rw [hv,zero_mul,zero_mul]
  have he : p.E (u*v) = p.E u * (revise p u).E v := (post_E_mul p hu _).symm
  rw [evidence,he,log_mul hp hv]
  rfl

theorem Block.iterated (r : Block L a) (_s : Block K b) (p : Dist S) (f : ℝ → ℝ → ℝ) :
    planted p L (fun u => planted (revise p u) K (fun v => f (evidence p u) (evidence p (u*v)))) =
      planted p L (fun u => planted (revise p u) K
        (fun v => f (evidence p u) (evidence p u + evidence (revise p u) v))) := by
  unfold planted
  apply r.eq
  intro u hu
  by_cases hz : p.E u = 0
  · simp [hz]
  exact congrArg (p.E u * ·) (congrArg K (funext fun v => by
    by_cases hv : (revise p u).E v = 0
    · simp [hv]
    dsimp only
    rw [mul_left_cancel₀ hv (evidence_add p (box_nn hu) hz v)]))
end
end Sockets


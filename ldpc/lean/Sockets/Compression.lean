module
public import Sockets.Lower

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T X U : Type} [Fintype S] [Fintype T] [Fintype X] {a b : ℝ}
  {p : Dist S} {q : Dist T} {u : S → ℝ} {v : T → ℝ} {f : Dist T → ℝ}
  {L : Rate S} {K : Rate T} {n : ℕ}

/-- Weighted pushforward under an identity for unnormalized likelihoods.
    Zero-probability observations vanish before any division. -/
theorem project_weight (r : S → T) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ g : T → ℝ, p.E (fun z => u z * g (r z)) = q.E (fun x => v x * g x))
    (f : Dist T → ℝ) :
    weighted p (fun x => f (x.image r)) ((p : S → ℝ)*u) =
      weighted q f ((q : T → ℝ)*v) := by
  have he : p.E u = q.E v := by simpa using h (fun _ => 1)
  rw [weighted_eq p _ (mul_nonneg p.nn hu),weighted_eq q _ (mul_nonneg q.nn hv)]
  change p.E u * _ = q.E v * _
  rw [he]
  by_cases hz : q.E v = 0
  · rw [hz,zero_mul,zero_mul]
  refine congrArg (q.E v * ·) (congrArg f (Dist.ext_E fun g => ?_))
  apply mul_left_cancel₀ hz
  rw [Dist.image_E,post_E_mul _ hv,← he,post_E_mul _ hu]
  exact h g

theorem Block.project_out (l : Block L a) (p : Dist S) (r : S → T)
    (κ : T → Dist S)
    (h : ∀ w : S → ℝ, ∀ g : T → ℝ,
      p.E (fun z => w z * g (r z)) = q.E (fun x => (κ x).E w * g x))
    (hf : Continuous f) :
    av (out p L) (fun u => f (u.image r)) = av (out q (shrink L κ)) f := by
  rw [l.out_test p (f := fun u => f (u.image r)) (hf.comp (Dist.image_ct r)),(shrink_chan l.toChan κ).out_test q hf]
  exact l.eq fun _ hw => project_weight r (box_nn hw) (fun x => (κ x).nonneg (box_nn hw))
    (h _) f

theorem Block.pull_out (l : Block K b) (p : Dist S) (r : S → T) (hf : Continuous f) :
    av (out p (pull K r)) (fun u => f (u.image r)) = av (out (p.image r) K) f := by
  rw [(l.map r).out_test p (f := fun u => f (u.image r)) (hf.comp (Dist.image_ct r)),l.out_test _ hf,pull_apply]
  refine l.eq fun w hw => project_weight r (fun z => (hw (r z)).1) (box_nn hw) ?_ f
  intro g
  rw [Dist.image_E]

theorem Block.out_adjoin {A : Rate (Config S n)} (l : Block A b) (p : Dist S)
    (q : Dist (Config S n)) {F : Dist (Config S (n+1)) → ℝ} (hf : Continuous F) :
    av (out (adjoin p q) (pull A old)) F =
      av (out q A) (fun u => F (adjoin p u)) := by
  rw [(l.map _).out_test _ hf,l.out_test q (f := fun u => F (adjoin p u)) (hf.comp (adjoin_ct p)),pull_apply]
  exact l.eq fun _ hw => adjoin_weight p q (box_nn hw) F

def collapse (K : Rate (S × T)) (q : Dist T) : Rate S :=
  shrink K (fun x => (atom x).prod q)

variable {G : Rate (S × T)}

theorem collapse_block (l : Block G a) (q : Dist T) :
    Block (collapse G q) a := shrink_block l _

theorem collapse_apply (G : Rate (S × T)) (q : Dist T) (f : (S → ℝ) → ℝ) :
    collapse G q f = G fun v => f (fun x => q.E fun y => v (x,y)) := by
  simp only [collapse,shrink,push,Dist.prod_E,Dist.atom_E]

theorem gain_collapse (G : Rate (S × T)) (p : Dist S) (q : Dist T) :
    gain G (p.prod q) = gain (collapse G q) p := by
  simp only [gain,ridge,collapse_apply,Dist.prod_E]

theorem out_collapse (l : Block G a) (p : Dist S) (q : Dist T)
    {f : Dist S → ℝ} (hf : Continuous f) :
    av (out (p.prod q) G) (fun u => f (u.image Prod.fst)) =
      av (out p (collapse G q)) f := by
  refine l.project_out _ _ _ ?_ hf
  intro w g
  simp only [Dist.prod_E,Dist.atom_E,Dist.right]

theorem out_scalar (l : Block L a) (p : Dist S) (q : Dist T) :
    out q (shrink L (fun _ => p)) = pureLaw q := by
  apply av_ext
  intro f hf
  rw [av_pure,(shrink_chan l.toChan (fun _ : T => p)).out_test q hf]
  have he (w : S → ℝ) (hw : w ∈ box S 0 a) :
      weighted q f ((q : T → ℝ)*(fun _ => p.E w)) = p.E w * f q := by
    rw [show (q : T → ℝ)*(fun _ => p.E w) = p.E w • (q : T → ℝ) by ext; simp [mul_comm],
      weighted_scale _ _ q.nn (p.nonneg (box_nn hw)),weighted_dist]
  exact (l.eq he).trans ((l.atom.right _ _).trans (by rw [l.mean_lik,one_mul]))

theorem append_scalar (l : Block L a) (m : Chan K b) (p : Dist S) (q : Dist T) :
    out q (K ⋆ₛ shrink L (fun _ => p)) = out q K := by
  apply av_ext
  intro f hf
  rw [m.tower (shrink_chan l.toChan _) q hf]
  simp only [out_scalar l,av_pure]

end
end Sockets


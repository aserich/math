module
public import Sockets.Localized

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q : Type} {k d m : ℕ} {a b c h A B : ℝ} {v : Fin k → Fin d}
  {i : Fin d} {j : Fin k} {D E : Fin k → Rate Q} {L K : Fin d → Rate Q}

variable [Fintype S] [Fintype T] [Fintype Q] {R : Rate S} {p : Dist S} {q : Dist T}

theorem Chan.project_out (l : Chan R a) (p : Dist S) (r : S → T)
    (κ : T → Dist S)
    (h : ∀ w : S → ℝ, ∀ g : T → ℝ,
      p.E (fun z => w z * g (r z)) = q.E (fun x => (κ x).E w * g x)) :
    project p r (out p R) = out q (shrink R κ) := by
  apply av_ext
  intro f hf
  have hc : Continuous (fun x : Dist S => f (x.image r)) := hf.comp (Dist.image_ct r)
  rw [project_av p r _ hf,l.out_test _ hc,(shrink_chan l κ).out_test q hf]
  have ht : Continuous (fun w : S → ℝ => fun x => (κ x).E w) :=
    continuous_pi fun _ => Dist.continuous_E continuous_const continuous_apply
  exact Supports.eq l.supp l.toRules (wt_ct p p hc) ((wt_ct q q hf).comp ht)
    fun _ hw => project_weight r (box_nn hw) (fun x => (κ x).nonneg (box_nn hw)) (h _) f

theorem Chan.scalar (l : Chan R a) (p : Dist S) :
    Offset (shrink R (fun _ : T => p)) skipObs (gain R p) := by
  refine ⟨fun q => by rw [gain_shrink,gain_skip,zero_add],fun q => ?_⟩
  apply av_ext
  intro f hf
  rw [skip_out,av_pure,(shrink_chan l (fun _ : T => p)).out_test q hf]
  have hc : Continuous fun w : S → ℝ => p.E w :=
    Dist.continuous_E continuous_const continuous_apply
  have ht : Continuous fun w : S → ℝ => fun _ : T => p.E w := continuous_pi fun _ => hc
  refine Eq.trans ?_ ((l.right (f q) hc).trans (by rw [l.mean_lik,one_mul]))
  apply Supports.eq l.supp l.toRules ((wt_ct q q hf).comp ht) (hc.mul continuous_const)
  intro w hw
  change weighted q f ((q : T → ℝ)*(fun _ => p.E w)) = p.E w * f q
  rw [show (q : T → ℝ)*(fun _ => p.E w) = p.E w • (q : T → ℝ) by ext; simp [mul_comm],
    weighted_scale _ _ q.nn (p.nonneg (box_nn hw)),weighted_dist]

omit [Fintype Q] in
theorem testRow_chan (hb : 1 ≤ b) (h : ∀ i, Chan (L i) b) :
    Chan (testRow L) (b^d) :=
  stack_chan hb fun i => (h i).lift_map _

theorem project_product (hb : 1 ≤ b) (h : ∀ i, Chan (L i) b)
    (p : Fin d → Dist Q) (i : Fin d) :
    project (joint p) (fun z => z i) (out (joint p) (testRow L)) = out (p i) (L i) := by
  let u := fun x => Function.update p i (atom x)
  let E := fun j => shrink (L j) (fun x => u x j)
  have he (j) : Chan (E j) b := shrink_chan (h j) _
  have hx : E i = L i := by
    funext f
    simp [E,u,shrink,push,Dist.atom_E]
  have hz (j) (hj : j ≠ i) : Offset (E j) skipObs (gain (L j) (p j)) := by
    simp only [E,u,Function.update_of_ne hj]
    exact (h j).scalar _
  have hs : shrink (testRow L) (fun x => joint (u x)) = stack E := by
    funext f
    simp only [testRow,E,shrink,push,stack_pull]
    rw [stack_map (v := fun j w x => (u x j).E w)]
    exact congrArg (tensor L) (funext fun w => congrArg f (funext fun x => joint_E_prod (u x) w))
  refine Eq.trans ((testRow_chan hb h).project_out (q := p i) (joint p) (fun z => z i)
    (fun x => joint (u x)) ?_) ?_
  · intro w g
    rw [← refresh_joint p i,Dist.swap]
    simp only [u,Function.update_self,← joint_set,Dist.image_E,Dist.right]
  rw [hs,(Offset.rest (u := fun j => gain (L j) (p j)) i hz hb he).law,hx]

end
end Sockets


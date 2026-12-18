module
public import Sockets.Interface

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T X U : Type} [Fintype S] [Fintype T] [Fintype X] {a b : ℝ}
  {p : Dist S} {q : Dist T} {u : S → ℝ} {v : T → ℝ} {f : Dist T → ℝ}
  {L : Rate S} {K : Rate T} {n : ℕ}

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] {k : ℕ}
  {G : Rate (S × (I → Q))}

theorem Block.no_information (l : Block L a) (q : Dist T) (p : Dist X) (v : X → S) (r : X → T)
    (h : ∀ w : S → ℝ, ∀ g : T → ℝ,
      p.E (fun z => w (v z) * g (r z)) = (p.image v).E w * q.E g)
    (hf : Continuous f) :
    av (out p (pull L v)) (fun u => f (u.image r)) = f q := by
  rw [(l.map _).out_test p (f := fun u => f (u.image r)) (hf.comp (Dist.image_ct r)),pull_apply]
  refine Eq.trans ?_ (((shrink_chan l.toChan (fun _ : T => p.image v)).out_test q hf).symm.trans ?_)
  · refine l.eq fun u hu => project_weight r (fun x => (hu (v x)).1)
      (v := fun _ => (p.image v).E u) (fun _ => (p.image v).nonneg (box_nn hu))
      (fun g => (h u g).trans (q.left _ _).symm) f
  rw [out_scalar l,av_pure]

theorem joint_option (u : Option I → Dist Q) :
    (joint u).image (fun z => (z none,z ∘ some)) =
      (u none).prod (joint (u ∘ some)) := by
  refine image_via (joint u) (Equiv.piOptionEquivProd (β := fun _ => Q)) _ ?_
  intro z
  rw [joint_apply,Fintype.prod_option]
  rfl

theorem option_pair (u : Option I → Dist Q) (w : (I → Q) → ℝ) (g : Q → ℝ) :
    (joint u).E (fun z => w (z ∘ some) * g (z none)) =
      (joint (u ∘ some)).E w * (u none).E g := by
  have hh := (joint u).image_E (fun z => (z none,z ∘ some))
    (fun z => w z.2 * g z.1)
  rw [joint_option,Dist.prod_E] at hh
  exact hh.symm.trans (by simp only [Dist.right,Dist.left])

def prune (x : S × (Option I → Q)) : S × (I → Q) := (x.1,x.2 ∘ some)
def spare (x : S × (Option I → Q)) : Q := x.2 none
def sparePrior (q : Dist (Option I → Q)) := q.image fun z => z none

theorem spare_independent (p : Dist S) (u : Option I → Dist Q)
    (w : S × (I → Q) → ℝ) (g : Q → ℝ) :
    (p.prod (joint u)).E (fun z => w (prune z) * g (spare z)) =
      ((p.prod (joint u)).image prune).E w * (u none).E g := by
  rw [Dist.image_E,Dist.prod_E,Dist.prod_E,← p.right]
  refine p.eq fun x => ?_
  have he (f : Q → ℝ) := option_pair u (fun z => w (x,z)) f
  have hv := he (fun _ => 1)
  simp only [Dist.const,mul_one] at hv
  rw [← hv] at he
  exact he g

/-- Average displacement of the posterior of one extra, unobserved slot. -/
def shiftFee (p : Dist S) (G : Rate (S × (I → Q))) (_μ : Fin k → Trial Q)
    (q : Dist (Option I → Q)) :=
  av (out (p.prod q) (pull G prune)) fun u => diff (sparePrior q) (u.image spare)

theorem shiftFee_ct (p : Dist S) (g : Block G a) (k : ℕ) :
    Continuous (Function.uncurry (shiftFee (k := k) p G)) := by
  have hc : Continuous (@sparePrior I Q _ _ _) := Dist.image_ct _
  refine av_vary (ν := fun z : (Fin k → Trial Q) × Dist (Option I → Q) =>
    out (p.prod z.2) (pull G prune))
    (f := fun (z : (Fin k → Trial Q) × Dist (Option I → Q))
      (u : Dist (S × (Option I → Q))) => diff (sparePrior z.2) (u.image spare))
    ((g.map _).out_ct.comp (Dist.prod_ct continuous_const continuous_snd)) ?_
  exact diff_ct.comp ((hc.comp continuous_fst.snd).prodMk ((Dist.image_ct spare).comp continuous_snd))

theorem shiftFee_zero (p : Dist S) (g : Block G a) (μ : Fin k → Trial Q)
    (u : Option I → Dist Q) :
    shiftFee p G μ (joint u) = 0 := by
  have he : sparePrior (joint u) = u none :=
    Dist.ext_E fun f => (Dist.image_E _ _ _).trans (joint_one u none f)
  rw [shiftFee,he,g.no_information (u none) _ prune spare (spare_independent p u)
    (f := fun x => diff (u none) x) (diff_ct.comp (continuous_const.prodMk continuous_id))]
  simp [diff]

end
end Sockets


module
public import Sockets.TypedEntropy

@[expose] public section
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section
namespace Sockets
variable {S T Q Y : Type} [Fintype S] [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {L K U V : Rate S} {μ ν : Fin k → Trial Q} {q : Fin k → Dist Q}
  {W : Rate (Config Q k)} {P : Profile Q Y d m k}


/-- Test-independent support. The Radon--Nikodym realization uses a nonnegative
likelihood vector at every point, including null points. -/
def PositiveInput {X : Type} (R : Rate X) :=
  ∀ F G, (∀ v, 0 ≤ v → F v = G v) → R F = R G

omit [Fintype S] in
theorem Block.on_input (r : Block L a) : PositiveInput L :=
  fun _ _ he => r.eq fun _ hv => he _ (box_nn hv)

omit [Fintype S] in
theorem Chan.commutes {I : Type} [Fintype I] (r : Chan L a) (u : Dist I)
    {f : (S → ℝ) → I → ℝ} (hf : ∀ i, Continuous fun w => f w i) :
    L (fun w => u.E (f w)) = u.E fun i => L fun w => f w i := by
  unfold Dist.E
  rw [r.sum (f:=fun i w => u i * f w i) univ (fun i _ => continuous_const.mul (hf i))]
  simp only [r.left _ (hf _)]

theorem penalty_regular (l : Chan W b) (hw : PositiveInput W)
    (h : ∀ i, Bary (q i) (μ i)) :
    penalty W μ = known (joint q) W + ((k:ℝ)-1) * H W μ -
      ∑ i, known (q i) (message W μ i) := by
  let f := fun w : Config Q k → ℝ => (joint q).E (fun z => phi (w z))
  let g := fun w : Config Q k → ℝ => inputs μ (fun u => phi (multi w u))
  let d := fun (w : Config Q k → ℝ) (i : Fin k) =>
    (q i).E (fun x => inputs μ (fun u => phi (slice w u i x)))
  have la (i : Fin k) (x : Q) : Continuous fun w =>
      inputs μ (fun u => phi (slice w u i x)) :=
    (inputs_mean μ).vary (f:=fun w u => phi (slice w u i x))
      (phi_ct.comp ((continuous_apply x).comp (slice_ct i)))
  have ca : Continuous f :=
    Dist.continuous_E continuous_const fun z => phi_ct.comp (continuous_apply z)
  have cb : Continuous g := (inputs_mean μ).vary
    (f:=fun w u => phi (multi w u)) (phi_ct.comp multi_ct)
  have cd (i) : Continuous (fun w => d w i) := Dist.continuous_E continuous_const (la i)
  have he : penalty W μ = W fun w => f w + ((k:ℝ)-1) * g w - ∑ i, d w i :=
    hw _ _ fun _ hv => tensor_dependence h hv
  have hf : W f = known (joint q) W :=
    l.commutes _ (f:=fun w z => phi (w z)) (fun z => phi_ct.comp (continuous_apply z))
  have hg : W g = H W μ :=
    l.toRegular.flip (inputs_mean μ).toRegular (f := fun w u => phi (multi w u))
      (phi_ct.comp multi_ct)
  have hd (i : Fin k) : W (fun w => d w i) = known (q i) (message W μ i) := by
    refine (l.commutes (q i) (f:=fun w x => inputs μ (fun u => phi (slice w u i x))) (la i)).trans ?_
    apply (q i).eq
    intro x
    exact l.toRegular.flip (inputs_mean μ).toRegular
      (f := fun w u => phi (slice w u i x)) (phi_ct.comp ((continuous_apply x).comp (slice_ct i)))
  have cp : Continuous fun w => ((k:ℝ)-1)*g w := continuous_const.mul cb
  have co : Continuous fun w => f w + ((k:ℝ)-1)*g w := ca.add cp
  rw [he,l.sub co (continuous_finsetSum univ fun i _ => cd i),
    l.add ca cp,l.left _ cb,
    l.sum (f:=fun i w => d w i) univ (fun i _ => cd i),hf,hg]
  simp only [hd]

theorem Localized.regular_charge {w : Fin k → Fin m} {R : Fin m → Rate (Config Q k)}
    (l : Localized w R) (h : ∀ i, Chan (R i) b) (hw : ∀ i, PositiveInput (R i)) (hq : ∀ i, Bary (q i) (μ i)) :
    ∑ r, penalty (R r) μ = (∑ r, known (joint q) (R r)) +
      ((∑ i, H (R (w i)) μ) - ∑ r, H (R r) μ) -
      ∑ i, known (q i) (message (R (w i)) μ i) := by
  have he (r : Fin m) : penalty (R r) μ =
      known (joint q) (R r) - H (R r) μ +
        ∑ i, (H (R r) μ - known (q i) (message (R r) μ i)) := by
    rw [penalty_regular (h r) (hw r) hq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hi (i : Fin k) : ∑ r, (H (R r) μ - known (q i) (message (R r) μ i)) =
      H (R (w i)) μ - known (q i) (message (R (w i)) μ i) := by
    rw [sum_eq_single (w i) _ (by simp)]
    exact fun r _ hr => sub_eq_zero.mpr (l.unused hr (q i) μ).symm
  simp only [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_comm (s := univ) (t := univ)]
  simp only [hi,sum_sub_distrib]
  ring


end Sockets

module
public import Sockets.Block
public import Sockets.Entropy

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q Y : Type} [Fintype S] [Fintype Q] {k d m n : ℕ} {a b c h t : ℝ}
  {L K U V : Rate S} {D E : Fin k → Rate S} {v : S → ℝ}
  {p : Dist S} {μ ν : Fin k → Trial Q} {q : Fin k → Dist Q}
  {W : Rate (Config Q k)}

/-- Expected posterior total correlation at one observed factor. -/
def penalty (W : Rate (Config Q k)) (μ : Fin k → Trial Q) :=
  W fun w => inputs μ (dependence w)

theorem penalty_nonnegative (l : Block W b) (μ : Fin k → Trial Q) :
    0 ≤ penalty W μ :=
  l.pos fun _ hw => (inputs_mean μ).pos (dependence_ct (box_nn hw))
    fun _ _ => dependence_nn (box_nn hw) _

theorem penalty_eq (l : Block W b) (h : ∀ i, Bary (q i) (μ i)) :
    penalty W μ = known (joint q) W + ((k:ℝ)-1) * H W μ -
      ∑ i, known (q i) (message W μ i) := by
  let f := fun w : Config Q k → ℝ => (joint q).E (fun z => phi (w z))
  let g := fun w : Config Q k → ℝ => inputs μ (fun u => phi (multi w u))
  let d := fun (w : Config Q k → ℝ) (i : Fin k) =>
    (q i).E (fun x => inputs μ (fun u => phi (slice w u i x)))
  have he : penalty W μ = W fun w => f w + ((k:ℝ)-1) * g w - ∑ i, d w i :=
    l.eq fun _ hw => tensor_dependence h (box_nn hw)
  have hf : W f = known (joint q) W :=
    l.atom.commute _ (fun w z => phi (w z))
  have hg : W g = H W μ :=
    l.toRegular.flip (inputs_mean μ).toRegular (f := fun w u => phi (multi w u))
      (phi_ct.comp multi_ct)
  have hd (i : Fin k) : W (fun w => d w i) = known (q i) (message W μ i) := by
    refine (l.atom.commute (q i) (fun w x => inputs μ (fun u => phi (slice w u i x)))).trans ?_
    apply (q i).eq
    intro x
    exact l.toRegular.flip (inputs_mean μ).toRegular
      (f := fun w u => phi (slice w u i x)) (phi_ct.comp ((continuous_apply x).comp (slice_ct i)))
  rw [he,l.atom.sub,l.atom.add,l.atom.left,l.atom.sum univ d,hf,hg]
  simp only [hd]

end
end Sockets


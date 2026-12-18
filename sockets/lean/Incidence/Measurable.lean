import TypedOutputs
import Incidence.Separated
open Selection Sockets Finset Filter Topology MeasureTheory
noncomputable section
namespace Codes.Compare

variable {Q S Y : Type} [Fintype Q] [Fintype S] [DecidableEq Y]
    {d m k : ℕ} {a b : ℝ} {D : Rate S} {P : Profile Q Y d m k}


theorem atomic (h : Block D b) : Approximable D b :=
  ⟨h.toChan,fun _ he => ⟨D,h,Finer.refl _,fun _ => by simpa using he.le⟩⟩

theorem reduced (h : Approximable D b) (f : Q → S) :
    Approximable (pull D f) b := by
  refine ⟨h.1.lift_map f,fun δ hδ => ?_⟩
  obtain ⟨U,hu,ho,hg⟩ := h.2 _ hδ
  exact ⟨pull U f,hu.map f,pull_order f ho,hg.pullback f⟩

/-- Site-by-site variational formula for arbitrary approximable channels.
The equality of updates holds on all trials, not only along selected branches. -/
theorem separated [Nonempty Q] (h : P.Separated b)
    (l : ∀ i, Approximable (P.obs i) b) (r : ∀ j, Approximable (P.fac j) b) :
    ∃ c, IsGreatest {z | ∃ μ, P.step 1 μ = μ ∧ P.uncertainty 1 μ = z} c ∧
        Tendsto P.posteriorEntropy atTop (𝓝 c) := by
  obtain ⟨c,hc,_,he⟩ := profiles P h.ge l r
  refine ⟨_,h.separated_maximum ⟨zero_le_one,le_rfl⟩ hc,?_⟩
  rw [← h.price,← add_div]
  exact he

variable [Nonempty Q]
def readPorts (w : Fin k → Fin m) (r : Fin m) (x : Config Q k) (i : {j // w j = r}) : Q :=
  x i.val

variable {A : Fin d → Type} {T : Fin m → Type}
    [∀ i, MeasurableSpace (A i)] [∀ r, MeasurableSpace (T r)]
    (p : Fin d → Selection.Dist Q) (v : Fin k → Fin d) (w : Fin k → Fin m)
    (tag : Fin k → Y) (L : ∀ i, Q → Measure (A i))
    (W : ∀ r, ({j // w j = r} → Q) → Measure (T r))
    [∀ i x, IsProbabilityMeasure (L i x)] [∀ r z, IsProbabilityMeasure (W r z)]

def profileLaw : Profile Q Y d m k :=
  ⟨p,fun i => Channel.full (L i),v,w,
    fun r => pull (Channel.full (W r)) (readPorts w r),tag⟩

omit [DecidableEq Y] in
theorem site_channels :
    let P := profileLaw p v w tag L W
    ∃ c, P.Separated c ∧ (∀ i, Approximable (P.obs i) c) ∧ (∀ r, Approximable (P.fac r) c) := by
  let V := profileLaw p v w tag L W
  let sizes (r : Fin m) := (Fintype.card ({j // w j = r} → Q) : ℝ)
  let c := 1 + (Fintype.card Q:ℝ) + ∑ r, sizes r
  have hn (r) : 0 ≤ sizes r := Nat.cast_nonneg _
  have hs : 0 ≤ ∑ r, sizes r := sum_nonneg fun r _ => hn r
  have hl (i) : Approximable (V.obs i) c := widen (output (L i)) (by unfold c; linarith)
  have hw (r) : Approximable (V.fac r) c := by
    refine widen (reduced (output (W r)) (readPorts w r)) ?_
    have he := single_le_sum (f:=sizes) (fun i _ => hn i) (mem_univ r)
    exact he.trans (le_add_of_nonneg_left (by positivity))
  have hlc : Localized w V.fac := by
    intro r F G hg
    apply congrArg (av (Channel.law (W r)))
    funext y
    apply hg
    intro x z hh
    exact congrArg (Channel.expand y)
      (show readPorts w r x = readPorts w r z from funext fun j => hh j j.property)
  have hpos (r) : PositiveInput (V.fac r) := by
    intro F G he
    apply congrArg (av (Channel.law (W r)))
    funext y
    apply he
    intro x
    exact mul_nonneg (Nat.cast_nonneg _) (y.nn _)
  exact ⟨c,⟨by unfold c; linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card Q)],
    fun i => (hl i).1,fun r => (hw r).1,hlc,hpos⟩,hl,hw⟩

theorem all_channels :
    let P := profileLaw p v w tag L W
    ∃ c, IsGreatest {z | ∃ μ, P.step 1 μ = μ ∧ P.uncertainty 1 μ = z} c ∧
        Tendsto P.posteriorEntropy atTop (𝓝 c) := by
  obtain ⟨_,hs,hl,hw⟩ := site_channels p v w tag L W
  exact separated hs hl hw
end Codes.Compare

module
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-! The two scalar envelope arguments used for thresholds and GEXIT.
The thresholds live in WithTop ℝ, including the case of no positive value. -/
@[expose] public section
open Real Filter Topology Finset
noncomputable section
namespace Codes.Envelope

def threshold (H : Set ℝ) (P : ℝ → Prop) : WithTop ℝ :=
  sInf ((fun h : ℝ => (h : WithTop ℝ)) '' {h | h ∈ H ∧ P h})

@[simp] theorem threshold_empty {H : Set ℝ} {P : ℝ → Prop}
    (h : ∀ x ∈ H, ¬ P x) : threshold H P = ⊤ := by
  have he : {x | x ∈ H ∧ P x} = (∅ : Set ℝ) :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => h x hx.1 hx.2
  simp [threshold,he]

def onset (H : Set ℝ) (E : ℝ → ℕ → ℝ) :=
  threshold H fun h => ∃ c : ℝ, 0 < c ∧ Tendsto (E h) atTop (𝓝 c)

def potential {X : Type} (H : Set ℝ) (B : ℝ → X → ℝ) :=
  threshold H fun h => ∃ x, 0 < B h x

theorem pointwise {X : Type} (H : Set ℝ) (E : ℝ → ℕ → ℝ) (B : ℝ → X → ℝ)
    (sel : ∀ h ∈ H, ∃ x, (∀ y, B h y ≤ B h x) ∧ Tendsto (E h) atTop (𝓝 (B h x))) :
    onset H E = potential H B := by
  unfold onset potential threshold
  congr 2
  ext h
  change (h ∈ H ∧ ∃ c : ℝ, 0 < c ∧ Tendsto (E h) atTop (𝓝 c)) ↔
    (h ∈ H ∧ ∃ x, 0 < B h x)
  refine and_congr_right (fun hh => ?_)
  obtain ⟨x,hx,ht⟩ := sel h hh
  constructor
  · rintro ⟨c,hc,hl⟩
    exact ⟨x,(tendsto_nhds_unique hl ht) ▸ hc⟩
  rintro ⟨y,hy⟩
  exact ⟨_,hy.trans_le (hx y),ht⟩

theorem touch {E g : ℝ → ℝ} {h e a : ℝ}
    (hE : HasDerivAt E e h) (hg : HasDerivAt g a h)
    (he : E h = g h) (hl : ∀ᶠ u in 𝓝 h, g u ≤ E u) :
    e = a := by
  have hm : IsLocalMin (fun u => E u - g u) h := by
    filter_upwards [hl] with u hu
    change E h - g h ≤ E u - g u
    linarith
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hE.sub hg))

theorem gexit {A : Type} [Fintype A] {E : ℝ → ℝ} {h e c d : ℝ}
    {G : A → ℝ → ℝ} {a : A → ℝ}
    (hE : HasDerivAt E e h) (hg : ∀ i, HasDerivAt (G i) (a i) h)
    (he : E h = ((∑ i, G i h) + c) / d)
    (hl : ∀ᶠ u in 𝓝 h, ((∑ i, G i u) + c) / d ≤ E u) :
    e = (∑ i, a i) / d :=
  touch hE (((HasDerivAt.fun_sum (u:=univ) (A:=G) (A':=a) (fun i _ => hg i)).add_const c).div_const d) he hl

end Codes.Envelope

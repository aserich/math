module
public import Sockets.Saturation

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

variable {A R : Type} [Fintype A] [Fintype R]
  {p : Fin d → Dist Q} {v : Fin k → Fin d} {w : Fin k → Fin m} {tag : Fin k → Y}
  {α : Fin d → Dist A} {ρ : Fin m → Dist R} {L : Fin d → A → Q → ℝ}
  {W : Fin m → R → Config Q k → ℝ}

theorem Statement.product_eq_tensor {X : Type} (D : Fin d → (X → ℝ) → ℝ) (f : (Fin d → X) → ℝ) :
    Statement.product D f = Selection.tensor D f := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Statement.product,Selection.tensor]; simp only [ih]

namespace Profile

def identityLaw (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :=
  ∀ i f, Continuous f → av (μ i) f = (routes P.tag i).E fun j =>
    let a := P.home j
    (P.obs a ⋆ₛ stack (omitAt (keepFor P.home (P.received t μ) a) j)) fun v =>
      weighted (P.prior a) f ((P.prior a : Q → ℝ)*v)

theorem Good.identity_iff (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    P.identityLaw t μ ↔ P.step t μ = μ := by
  have he (i) (f : Dist Q → ℝ) (hf : Continuous f) :
      av (P.step t μ i) f = (routes P.tag i).E fun j =>
        let a := P.home j
        (P.obs a ⋆ₛ stack (omitAt (keepFor P.home (P.received t μ) a) j)) fun v =>
          weighted (P.prior a) f ((P.prior a : Q → ℝ)*v) := by
    rw [step,lawSum_av _ _ _ hf]
    refine (routes P.tag i).eq fun j => ?_
    exact ((l.obs _).both (stack_chan l.ge
      (omit_chan l.ge (keep_chan P.home l.ge (l.feeds ht μ) (P.home j)) j))).out_test _ hf
  constructor
  · intro hm
    exact funext fun i => av_ext fun f hf => (he i f hf).trans (hm i f hf).symm
  intro hm i f hf
  rw [← he i f hf,hm]

def stated (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :=
  ((∑ i, gain (P.root t μ i) (P.prior i)) -
    t * ∑ r, ((P.arity r : ℝ)-1) * H (P.fac r) μ) / d

theorem Good.boundary [NeZero d] [Nonempty Q] (l : P.Good b) :
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1,
      ∃ μ, P.identityLaw t μ ∧ P.stated t μ = C t ∧
        ∀ ν, P.identityLaw t ν → P.stated t ν ≤ C t) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) ∧ Tendsto P.perVariable atTop (𝓝 (C 1)) := by
  obtain ⟨C,hC,hs,hl⟩ := l.formula
  refine ⟨C,fun t ht => ?_,hs,hl⟩
  simp only [l.identity_iff ht,stated,← expansion]
  exact hC t ht

def setup (p : Fin d → Dist Q) (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
    (α : Fin d → Dist A) (L : Fin d → A → Q → ℝ)
    (ρ : Fin m → Dist R) (W : Fin m → R → Config Q k → ℝ) : Profile Q Y d m k :=
  ⟨p,fun i => draw (α i) (L i),v,w,fun i => draw (ρ i) (W i),tag⟩

omit [DecidableEq Y] in
theorem finite (p : Fin d → Dist Q) (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
    (hL : ∀ i a x, 0 ≤ L i a x) (hl : ∀ i x, (α i).E (fun a => L i a x) = 1)
    (hW : ∀ i y z, 0 ≤ W i y z) (hw : ∀ i z, (ρ i).E (fun y => W i y z) = 1)
    (hc : ∀ i y, Uses w i (W i y)) : ∃ b, Good (setup p v w tag α L ρ W) b := by
  choose f hf using fun i => finite_block (α i) (hL i) (hl i)
  choose g hg using fun i => finite_block (ρ i) (hW i) (hw i)
  obtain ⟨a,ha⟩ := (Set.finite_range f).bddAbove
  obtain ⟨c,hc'⟩ := (Set.finite_range g).bddAbove
  exact ⟨max 1 (max a c),le_max_left _ _,
    fun i => (hf i).wider ((ha (Set.mem_range_self i)).trans
      ((le_max_left _ _).trans (le_max_right _ _))),
    fun i => (hg i).wider ((hc' (Set.mem_range_self i)).trans
      ((le_max_right _ _).trans (le_max_right _ _))),localized_draw ρ hc⟩

end Profile

end
end Sockets


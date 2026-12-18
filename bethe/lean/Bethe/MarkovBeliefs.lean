module
public import Bethe.MarkovSum
public import Bethe.UniqueCoupling
public import Bethe.Routes

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {T : Tree} {c w a b t W p q : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

/-- The two cavity spins fit both marginals of this incidence. -/
def Matched (T : Tree) (c : ℝ) (x : T.V → ℝ) (u : T.V → ℕ → ℝ) (v : T.V) :=
  ∀ i ∈ T.ports v, Fit c (T.w v i) (x v) (x (T.move v i))
    (spin c (u v i)) (spin c (T.flip u v i))

theorem matched (hx : T.BP c x u) (hc : 0 < c) : ∀ᵐ v ∂T.μ, Matched T c x u v := by
  have hh := hx.root.and hx.solved.balance
  filter_upwards [hh,T.ae_move hh] with v hv hn i hi
  obtain ⟨hl,hr⟩ := hn i hi
  have he := hr _ (T.incidence _ _ hi)
  rw [hv.1,hl,← hv.2 i hi,← he,receive,receive,T.same _ _ hi]
  have hf : T.flip u (T.move v i) (T.back v i) = u v i := T.flip_flip u hi
  rw [hf]
  exact pair_fit hc (T.hw _ _) _ _

/-- Each row of the transition is the conditional distribution of the
unique maximizer of the two-spin variational problem, even for w=0. -/
theorem Matched.optimal {v : T.V} {i : ℕ} (hm : Matched T c x u v)
    (hc : 0 < c) (hi : i ∈ T.ports v) :
    ∃! ρ : Dist (Bool × Bool), Coupled (x v) (x (T.move v i)) ρ ∧
      edgeTerm c (T.w v i) (x v) (x (T.move v i)) ρ - log (1+T.w v i) =
        K c (T.w v i) (x v) (x (T.move v i)) ∧
      ∀ s j, Bethe.mass (x v) s * Bethe.mass (step T c u v i s) j = ρ (s,j) := by
  have hh := hm i hi
  have hw := T.hw v i
  refine ⟨Fit.joint hc hw hh,⟨Fit.coupled hc hw hh,?_,conditional hc hw hh⟩,?_⟩
  · rw [Fit.maximum hc hw hh,K]
  rintro ρ ⟨hρ,hv,_⟩
  exact (coupling_unique hc hw (hh.marginal hc hw) (hh.flip.marginal hc hw)).unique
    ⟨hρ,hv⟩ ⟨Fit.coupled hc hw hh,by rw [Fit.maximum hc hw hh,K]⟩

theorem Matched.consistency {v : T.V} {i : ℕ} (hm : Matched T c x u v)
    (hc : 0 < c) (hi : i ∈ T.ports v) (j : Bool) :
    x v * Bethe.mass (step T c u v i true) j +
    (1-x v) * Bethe.mass (step T c u v i false) j = Bethe.mass (x (T.move v i)) j := by
  have hh := hm i hi
  have he := (Fit.row hc (T.hw v i) hh.flip j).symm
  rw [Fintype.sum_bool,Fit.atom_flip,Fit.atom_flip _ _ _ _ j false] at he
  exact (congrArg₂ (· + ·) (conditional hc (T.hw _ _) hh true j)
    (conditional hc (T.hw _ _) hh false j)).trans he.symm

theorem mean_mix (u : T.V → ℕ → ℝ) (v : T.V)
    (ha : UnitProb a) (hb : UnitProb b)
    (hq : UnitProb q) (he : p*a+(1-p)*b = q) (l : List ℕ) :
    p * mean T c u v a l + (1-p)*mean T c u v b l = mean T c u v q l := by
  cases l with
  | nil => rw [mean_root _ _ _ _ ha,mean_root _ _ _ _ hb,mean_root _ _ _ _ hq,he]
  | cons i l =>
    rw [mean_cons _ _ _ _ ha,mean_cons _ _ _ _ hb,mean_cons _ _ _ _ hq,← he]
    ring

theorem all_sites (hc : 0 < c) (hx : T.Trial c x)
    (hm : ∀ᵐ v ∂T.μ, Matched T c x u v) :
    ∀ᵐ v ∂T.μ, ∀ l, T.visits v l → mean T c u v (x v) l = x (T.arrival v l) := by
  rw [ae_all_iff]
  intro l
  induction l with
  | nil => exact Eventually.of_forall fun v _ => mean_root _ _ _ _ (hx.unit hc _)
  | cons i l ih =>
    filter_upwards [hm,T.ae_move ih] with v hv hn hl
    obtain ⟨hi,hvisit,_⟩ := (T.visit_cons _ _ _).mp hl
    rw [mean_cons _ _ _ _ (hx.unit hc v),arrival]
    refine Eq.trans (mean_mix _ _ (p:=x v) (legal hc (T.hw v i) (T.flip u v i) true)
      (legal hc (T.hw v i) (T.flip u v i) false) (hx.unit hc (T.move v i)) ?_ l) (hn i hi hvisit)
    exact hv.consistency hc hi true

end
end Bethe.Tree.Markov

-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Cloud

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p L : ℕ} {α : Type} [Fintype α]

def proxy (F : Table κ p) (j : Fin (p+1)) (P : FiniteLaw α) (f : α → Source L) (k : ℕ) :=
  averaged F j P f (zeroPoint L) k

def withNew (F : Table κ p) (j : Fin (p+1)) (P : FiniteLaw α) (f : α → Source L)
    (v : control L p) (k : ℕ) :=
  coinMean (fun e => averaged F j P f (feed (zeroPoint L) F (v,e)) k)

lemma proxy_count (F : Table κ p) (j : Fin (p+1)) (P : FiniteLaw α) (f : α → Source L) (k : ℕ) :
    proxy F j P f k = sampling (reference P j f).law k
      (fun xs => fairStar F (xs.map (reference P j f).v)) :=
  cloud_cost F j P f (firm_zero L) k

lemma new_count (F : Table κ p) (j : Fin (p+1)) (P : FiniteLaw α) (f : α → Source L)
    (v : control L p) (k : ℕ) :
    withNew F j P f v k = sampling (reference P j f).law k
      (fun xs => fairStar F (v::xs.map (reference P j f).v)) := by
  let V := reference P j f
  let g := fun (xs : List (Fin V.n)) (e : κ) => signedAvg (xs.map V.v)
    (fun ms => value (stack F (feed (zeroPoint L) F (v,e)) ms))
  have hh (e) : averaged F j P f (feed (zeroPoint L) F (v,e)) k =
      sampling V.law k (fun xs => g xs e) :=
    cloud_cost F j P f ((firm_zero L).act (atom F (v,e))) k
  rw [withNew,← coin_mean]
  simp_rw [hh]
  rw [← samp_expected]
  congr 1; funext xs
  rw [coin_mean,fairStar,signedAvg,← random_avg]
  simp only [g,← random_avg]
  rw [← coin_mean]
  unfold Fusion.Batch.avg
  rw [FiniteLaw.expect_comm]
  simp only [coin_mean]
  rfl

lemma proxy_site (F : Table κ p) (d : ℝ≥0) (j : Fin (p+1)) (P : FiniteLaw α)
    (f : α → Source L) :
    (∫ k, proxy F j P f k ∂poissonMeasure (intensity p d)) = siteVal d F (reference P j f) :=
  integral_congr_ae (ae_of_all _ (proxy_count F j P f))

lemma new_marginal (F : Table κ p) (d : ℝ≥0) (j : Fin (p+1)) (P : FiniteLaw α)
    (f : α → Source L) (v : control L p) :
    (∫ k, withNew F j P f v k - proxy F j P f k ∂poissonMeasure (intensity p d)) =
      first d F (reference P j f) v := by
  apply integral_congr_ae
  apply ae_of_all
  intro k
  dsimp only
  rw [new_count,proxy_count,← samp_sub]

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

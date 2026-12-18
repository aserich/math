module
public import Bethe.GWOpen

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} (B : Branch D)

variable {w p : ℝ}

def till (p : ℝ) (n : ℕ) (z : B.Arm) := 1-p*B.reach p n z.2
def forward (p : ℝ) (n d : ℕ) (z : ℕ → B.Arm) := ∏ j ∈ range d, B.till p n (z j)

theorem till_m (p : ℝ) (n : ℕ) : Measurable (B.till p n) :=
  measurable_const.sub (measurable_const.mul ((B.reach_m p n).comp measurable_snd))

theorem forward_m (p : ℝ) (n d : ℕ) : Measurable (B.forward p n d) :=
  Finset.measurable_fun_prod _ fun j _ => (B.till_m p n).comp (measurable_pi_apply j)

theorem forward_unit (hp : UnitProb p) (n d : ℕ) (z : ℕ → B.Arm) :
    UnitProb (B.forward p n d z) :=
  ⟨prod_nonneg fun i _ => (Growth.miss hp (B.reach_unit hp n (z i).2)).1,
    prod_le_one₀ (fun i _ => (Growth.miss hp (B.reach_unit hp n (z i).2)).1)
      (fun i _ => (Growth.miss hp (B.reach_unit hp n (z i).2)).2)⟩

theorem forward_avg (hp : UnitProb p) (n d : ℕ) :
    (∫ z, 1-B.forward p n d z ∂B.grove) = Growth.chance p (B.alive p n) d := by
  have hu := B.forward_unit hp n d
  have hi := int_bound (μ:=B.grove) (B.forward_m p n d) (L:=1) fun z =>
    (abs_of_nonneg (hu z).1).trans_le (hu z).2
  have he : (∫ a, B.till p n a ∂B.armLaw) = 1-p*B.alive p n := by
    have hh : MeasurePreserving Prod.snd B.armLaw B.ν := measurePreserving_snd
    have hf := (B.reach_int hp n).const_mul p
    have hm : Measurable (fun h => 1-p*B.reach p n h) :=
      measurable_const.sub (measurable_const.mul (B.reach_m p n))
    exact (expectation hh hm).trans (by
      erw [integral_sub (integrable_const _) hf,integral_const_mul,integral_const,
        probReal_univ,one_smul];rfl)
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  unfold forward
  rw [iid_product B.armLaw d (B.till_m p n),he]
  rfl

variable [D.Positive]

theorem alive_step (hp : UnitProb p) (n : ℕ) :
    B.alive p (n+1) = Growth.next D.palm count p (B.alive p n) := by
  let f (z : Tip W × (ℕ → B.Arm)) := 1-B.forward p n (count z.1) z.2
  have hm : Measurable f :=
    meas_select (f:=fun (z : Tip W × (ℕ → B.Arm)) d => 1-B.forward p n d z.2)
      (fun d => measurable_const.sub ((B.forward_m p n d).comp measurable_snd))
      (count_m.comp measurable_fst)
  have hi : Integrable f (D.palm.prod B.grove) := by
    refine int_bound hm (L:=1) fun z => ?_
    have he := B.forward_unit hp n (count z.1) z.2
    exact (abs_of_nonneg (sub_nonneg.mpr he.2)).trans_le (sub_le_self _ he.1)
  have he : B.alive p (n+1) = ∫ z, f z ∂D.palm.prod B.grove :=
    expectation B.law hm
  rw [he,integral_prod f hi]
  exact integral_congr_ae (Eventually.of_forall fun t => B.forward_avg hp n (count t))

end
end Bethe.GW.Branch

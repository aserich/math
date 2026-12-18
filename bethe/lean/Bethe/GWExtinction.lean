module
public import Bethe.GWHomogeneous

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} (B : Branch D)

variable {w p : ℝ}

def lasting (p : ℝ) (h : B.H) := limsup (fun n => B.reach p n h) atTop

theorem lasting_m (p : ℝ) : Measurable (B.lasting p) := Measurable.limsup (B.reach_m p)

variable [D.Positive] (hw : 0 ≤ w) (hc : 0 < c)

theorem load_limit {v : B.V} {i : ℕ} (hi : i ∈ B.tree.ports v) :
    Tendsto (fun n => B.reach (theta c w) n (B.own v i)) atTop
      (𝓝 ((B.uniform hw).survives hc v i)) :=
  ((B.uniform hw).prob_limit hc v i).congr' (Eventually.of_forall fun n => B.reaches hw hc n hi)

theorem lasting_eq {v : B.V} {i : ℕ} (hi : i ∈ B.tree.ports v) :
    B.lasting (theta c w) (B.own v i) = (B.uniform hw).survives hc v i :=
  (B.load_limit hw hc hi).limsup_eq

include hc hw

theorem reach_limit (h : B.H) :
    Tendsto (fun n => B.reach (theta c w) n h) atTop (𝓝 (B.lasting (theta c w) h)) := by
  let e : Bond W := (⟨0,le_rfl,D.cap⟩,0)
  have he := B.load_limit hw hc (B.port_in h e h)
  rw [own_attach] at he
  rw [lasting,he.limsup_eq]
  exact he

theorem lasting_unit (h : B.H) : UnitProb (B.lasting (theta c w) h) :=
  isClosed_Icc.mem_of_tendsto (B.reach_limit hw hc h)
    (Eventually.of_forall fun n => B.reach_unit (theta_unit hc hw) n h)

theorem lasting_int : Integrable (B.lasting (theta c w)) B.ν :=
  int_bound (B.lasting_m _) (fun h =>
    (abs_of_nonneg (B.lasting_unit hw hc h).1).trans_le (B.lasting_unit hw hc h).2)

theorem average_limit : Tendsto (B.alive (theta c w)) atTop (𝓝 (∫ h, B.lasting (theta c w) h ∂B.ν)) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (B.reach_m _ n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs]
      have he := B.reach_unit (theta_unit hc hw) n h
      exact (abs_of_nonneg he.1).trans_le he.2)
    (Eventually.of_forall (B.reach_limit hw hc))

theorem died :
    (B.uniform hw).percolation hc = 0 ↔
      (∫ h, B.lasting (theta c w) h ∂B.ν) = 0 := by
  let T := B.uniform hw
  rw [T.no_survival_iff hc,integral_eq_zero_iff_of_nonneg (fun h =>
    (B.lasting_unit hw hc h).1) (B.lasting_int hw hc)]
  constructor
  · intro hm
    have hh : ∀ᵐ v ∂B.vertices, ∀ i ∈ B.tree.ports v, B.lasting (theta c w) (B.own v i) = 0 := by
      filter_upwards [hm] with v hv i hi
      rw [B.lasting_eq hw hc hi]
      exact le_antisymm ((T.survives_le hc v i).trans_eq hv) measureReal_nonneg
    have he := Measure.ae_ae_of_ae_prod (B.to_edges (P:=fun v i =>
      B.lasting (theta c w) (B.own v i) = 0) hh)
    filter_upwards [he] with h ht
    obtain ⟨⟨e,g⟩,hv⟩ := ht.exists
    exact (congrArg (B.lasting (theta c w)) (B.own_attach h e g).symm).trans hv
  intro he
  have hh : ∀ᵐ a ∂B.edges, B.lasting (theta c w) a.1 = 0 :=
    measurePreserving_fst.quasiMeasurePreserving.ae he
  have hs : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, T.survives hc v i = 0 := by
    filter_upwards [B.to_vertices hh] with v hv i hi
    exact (B.lasting_eq hw hc hi).symm.trans (hv i hi)
  filter_upwards [T.ae_move hs] with v hv
  have hz (i) (hi : i ∈ T.ports v) : T.through hc v i = 0 := by
    unfold Tree.through Tree.flip
    rw [hv i hi _ (T.incidence v i hi),mul_zero]
  rw [T.escapes_eq hc,T.survives_step hc,erase_eq_of_notMem (T.spare_out v),
    prod_eq_one (fun i hi => by rw [hz i hi,sub_zero]),sub_self]

theorem percolation_iff :
    (B.uniform hw).percolation hc = 0 ↔ Growth.mean D.palm count (theta c w) ≤ 1 :=
  (B.died hw hc).trans (Growth.criterion D.palm count_m (theta_unit hc hw)
    (theta_lt hc hw) (B.alive_unit (theta_unit hc hw)) (B.alive_zero _)
      (B.alive_step (theta_unit hc hw)) (B.average_limit hw hc))

end
end Bethe.GW.Branch

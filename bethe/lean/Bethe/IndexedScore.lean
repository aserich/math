module
public import Bethe.IndexedDistribution

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}


open Bethe.Tree
variable (L : Law c W)

def charge (f : ℝ → ℝ) (r : Root c W) :=
  ∑ j ∈ r.1.near r.2, f (r.1.w r.2 j)
def edgeAverage (f : ℝ → ℝ) := (∫ r, charge f r ∂L.μ) / 2

def base := log (1+c) + edgeAverage L (baseBond c)
def value := log (1+c) * (∫ x, inverse x ∂experiment L) +
  edgeAverage L (fun w => reward w (theta c w))

theorem charge_eq (a : Net c W) (z : Hue) (i : ℕ) (f : ℝ → ℝ) :
    L.bare.star (fun v j => f (L.bare.w v j)) (a.seen z i) = charge f (a,i) := by
  change (∑ p ∈ (a.near i).image (a.rank z i), f (a.weight z i p)) = _
  rw [sum_image (a.rank_inj z i)]
  exact sum_congr rfl fun j hj => congrArg f (weight_rank z hj)

theorem charge_mean {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ v, L.bare.star (fun v j => f (L.bare.w v j)) v ∂L.bare.μ) =
      ∫ r, charge f r ∂L.μ :=
  L.expect (L.bare.mstar (fun i => hf.comp (L.bare.mw i))) fun a z i => charge_eq L a z i f

theorem base_eq : L.bare.B₀ c = base L := by
  have hm : Measurable (baseBond c) := by unfold baseBond;fun_prop
  rw [B₀,base,edgeAverage,charge_mean L hm]

theorem value_eq (hc : 0 < c) : (L.bare.percolate hc).value c = value L := by
  let f (w : ℝ) := reward w (theta c w)
  have hm : Measurable f := by unfold f reward theta h negMulLog; fun_prop
  have hs : (∫ x, L.bare.seeds.star (L.bare.percolate hc).pay x ∂L.bare.seeds.μ) =
      ∫ r, charge f r ∂L.μ := by
    let g := L.bare.star (fun v j => f (L.bare.w v j))
    change (∫ x, g x.1 ∂L.bare.μ.prod Labels.law) = _
    rw [integral_fun_fst g,probReal_univ,one_smul]
    exact charge_mean L hm
  rw [Decision.value,L.bare.bond_gain hc (fun _ => rfl),inverse_eq L hc,hs,mul_comm]
  rfl

theorem excess_integrable (hf : L.FiniteMean) : Integrable excess (experiment L) := by
  have hp : MeasurePreserving (fun x : Exp c W => x.1) (experiment L) L.μ := measurePreserving_fst
  refine (hp.integrable_comp_of_integrable hf).mono' mexcess.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  let a := x.1.1
  let i := x.1.2
  have h : arms (trim a x.2) i ⊆ a.near i := fun j hj => (adj.mp (mem_filter.mp hj).1).1
  have hh : (count (trim a x.2) i:ℝ) ≤ (a.near i).card := Nat.cast_le.mpr (card_le_card h)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ excess x from le_max_right _ _)]
  exact max_le ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 2)).trans hh) (Nat.cast_nonneg _)

theorem inverse_integrable : Integrable inverse (experiment L) := by
  refine int_bound minverse (L:=1) fun x => ?_
  rw [inverse,abs_of_nonneg (by positivity)]
  by_cases he : size x = ∞
  · simp [he]
  have hv : Nonempty (Cluster x) := ⟨⟨x.1.2,Relation.ReflTransGen.refl⟩⟩
  have ht : 1 ≤ size x := by
    change 1 ≤ (ENat.card (Cluster x) : ℝ≥0∞)
    exact_mod_cast (show 1 ≤ ENat.card (Cluster x) from Order.one_le_iff_pos.mpr ENat.card_pos)
  exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono he ht)

end
end Bethe.Net.Bond

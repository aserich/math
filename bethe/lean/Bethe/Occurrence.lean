module
public import Bethe.TracePattern

@[expose] public section
namespace Bethe.CM.Pattern
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {r : ℕ} (A : Pattern r) {W c : ℝ} {D : Data W} (K : Fields D) (P : Paint)


def occurs (C : Config) (W : ℝ) : Set (C.Pair W) := ⋃ X : Layout A C, X.event P W

theorem occurs_meas (C : Config) (W : ℝ) : MeasurableSet (A.occurs P C W) :=
  MeasurableSet.iUnion fun X => X.event_meas P W

theorem exclusive {B : Pattern r} (h : A ≠ B) (C : Config) (W : ℝ) :
    Disjoint (A.occurs P C W) (B.occurs P C W) := by
  apply Set.disjoint_left.mpr
  intro z ha hb
  obtain ⟨X,hx⟩ := Set.mem_iUnion.mp ha
  obtain ⟨Y,hy⟩ := Set.mem_iUnion.mp hb
  exact h (X.unique Y hx hy)

def spare (C : Config) (d k : ℕ) := ((C.count d - k : ℕ) : ℝ) / C.size

def budget (C : Config) :=
  (∏ v, spare C (A.deg v) (Fintype.card A.Node)) *
    (C.average⁻¹ ^ Fintype.card A.Link) * A.paintMass K P

def chance :=
  (∏ v, freq D (A.deg v)) * (D.mean⁻¹ ^ Fintype.card A.Link) * A.paintMass K P

theorem card_split : Fintype.card A.Node = 2 + Fintype.card A.Link := by
  let e := (Equiv.sumCongr A.roots (Equiv.refl A.Link)).trans
    (Equiv.sumCompl (fun v : A.Node => stem v.val))
  rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_bool]

theorem budget_eq (C : Config) :
    A.budget K P C =
      ((∏ v, (C.count (A.deg v) - Fintype.card A.Node)):ℕ) * A.perLayout K P C := by
  have hn := C.size_pos.ne'
  unfold budget spare perLayout Config.average
  rw [prod_div_distrib,prod_const,card_univ,A.card_split,pow_add,Nat.cast_prod,
    inv_div,div_pow,div_eq_mul_inv,div_eq_mul_inv,mul_inv,inv_pow,inv_pow]
  field_simp

theorem lower (C : Config) (ht : 0 < C.total) :
    A.budget K P C ≤ (C.pairLaw K).real (A.occurs P C W) := by
  have hd : Pairwise (fun X Y : Layout A C => Disjoint (X.event P W) (Y.event P W)) :=
    fun X _ hn => Set.disjoint_left.mpr fun _ hx hy => hn (X.same hx hy)
  have he : (∏ v, (C.count (A.deg v) - Fintype.card A.Node)) ≤ Fintype.card (Layout A C) := by
    rw [Fintype.card_coe (C.layouts A.deg)]
    exact C.layout_count A.deg
  rw [A.budget_eq,occurs,measureReal_iUnion_fintype hd (fun X => X.event_meas P W)]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (A.perLayout_nn K P C)).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun (X : Layout A C) _ => X.lower K P ht)

end
end Bethe.CM.Pattern

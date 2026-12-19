module
public import ModuleSAT.UpperSets

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

open scoped Classical

def touch (s : ℝ) (b : Bool) :=
  if b then 1 - exp (-(max s 0)) else exp (-(max s 0))

theorem touch_nn (s : ℝ) (b : Bool) : 0 ≤ touch s b := by
  cases b
  · exact (Real.exp_pos _).le
  simp [touch,sub_nonneg,Real.exp_le_one_iff]

def present (x : Rate G) : Dist (AddSubgroup G → Bool) :=
  ⟨fun z => ∏ C, touch (x C) (z C),fun _ => prod_nonneg fun _ _ => touch_nn _ _,by
    classical
    rw [← Fintype.prod_sum (fun C b => touch (x C) b)]
    simp [touch]⟩

def pile (z : AddSubgroup G → Bool) := ⨅ C, if z C then C else (⊤ : AddSubgroup G)

/-- Independent subgroup arrivals of intensities x. Negative coordinates are
    truncated only to extend this function continuously to the ambient space. -/
def site (x : Rate G) : Law G := (present x).image pile

theorem site_ct : Continuous (site (G := G)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro U
  simp only [Dist.E,present]
  apply continuous_finsetSum
  intro z _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro C _
  by_cases h : z C <;> simp only [touch,h,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem above_pile (z : AddSubgroup G → Bool) (S : AddSubgroup G) :
    above S (pile z) = ∏ C, above S (if z C then C else ⊤) := by
  simp only [above,pile,le_iInf_iff,mask_all]

theorem site_above (hx : 0 ≤ x) (S : AddSubgroup G) :
    (site x).E (above S) = exp (-charge x (hit S)) := by
  classical
  rw [site,Dist.image_E]
  change (∑ z, (∏ C, touch (x C) (z C)) * above S (pile z)) = _
  simp only [above_pile,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun C b => touch (x C) b * above S (if b then C else ⊤)),
    charge,← Finset.sum_neg_distrib,Real.exp_sum]
  apply prod_congr rfl
  intro C _
  have hc : 0 ≤ x C := hx C
  by_cases h : S ≤ C <;> simp [above,hit,mask,touch,h,max_eq_left hc]

theorem site_zero : site (0 : Rate G) = point ⊤ := by
  apply upper_ext
  intro S
  rw [site_above le_rfl,point_E]
  simp [above,mask,charge]

theorem site_E (hx : 0 ≤ x) (f : Rate G) :
    (site x).E f = ∑ S, coeff f S * exp (-charge x (hit S)) := by
  rw [upper_law]
  simp only [site_above hx,charge]

end
end ModuleSAT


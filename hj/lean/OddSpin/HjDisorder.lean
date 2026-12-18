module

public import OddSpin.HjCommon

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {N : ℕ} {b : ℝ}

theorem self_X (b : ℝ) (a : Pattern N) : pairX b a a = xOf b a := by
  simp only [pairX,xOf,innerSum,Function.comp_apply,←sq,signal_sq]
theorem self_Y (b : ℝ) (a : Pattern N) : pairY b a a = vOf b a := by
  simp only [pairY,vOf,innerSum,Function.comp_apply,←sq,other_sq]

theorem column_inner (hb : Small b) (hN : 0 < N) (a c : Pattern N) :
    dot (column b a) (column b c) = 2*b*pairX b a c := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hr := hb.rho_pos
  have h := hb.pos
  unfold column dot pairX innerSum
  rw [Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (by positivity)]
    simp only [Function.comp_apply]; ring

theorem common_energy (hb : Small b) (hN : 0 < N) (a : Pattern N) :
    energy (common b a) = 2*N*variancePart b (xOf b a) (vOf b a) := by
  simpa only [dot,←sq,energy,self_X,self_Y] using common_inner hb hN a a

theorem column_energy (hb : Small b) (hN : 0 < N) (a : Pattern N) :
    energy (column b a) = 2*(b*xOf b a) := by
  simpa only [dot,←sq,energy,self_X,mul_assoc] using column_inner hb hN a a

abbrev Disorder (N : ℕ) := (Coupling N → ℝ) × (Fin N → Fin N → ℝ)

def disorder (N : ℕ) : Measure (Disorder N) :=
  (normals (Coupling N)).prod (Measure.pi (fun _ : Fin N => normals (Fin N)))

instance (N : ℕ) : IsProbabilityMeasure (disorder N) := by unfold disorder; infer_instance

def aggregate (b : ℝ) (hN : 0 < N) (a : Pattern N) : Disorder N → Noise (nFree a) :=
  let i : Fin N := ⟨0,hN⟩
  Prod.map (standardized (0,i,i) (common b a))
    (fun w j => standardized i (column b a) (w (loc a j)))

def actual (b : ℝ) (hN : 0 < N) : Blocks N (disorder N) where
  noise := aggregate b hN
  marginal a :=
    ((standard_law ((0,⟨0,hN⟩,⟨0,hN⟩) : Coupling N) (common b a)).prod
      (select_rows (loc a) (loc_injective a) (standard_law (⟨0,hN⟩:Fin N) (column b a)))).hasLaw

theorem actual_first (hb : Small b) (hN : 0 < N) (a : Pattern N) (w : Disorder N) :
    √(2*N*variancePart b (xOf b a) (vOf b a))*((actual b hN).noise a w).1 =
      dot (common b a) w.1 := by
  rw [←common_energy hb hN]
  exact destandardize ((0,⟨0,hN⟩,⟨0,hN⟩) : Coupling N) (common b a) w.1

theorem actual_second (hb : Small b) (hN : 0 < N) (a : Pattern N) (w : Disorder N)
    (j : Fin (nFree a)) :
    √(2*(b*xOf b a))*((actual b hN).noise a w).2 j =
      dot (column b a) (w.2 (loc a j)) := by
  rw [←column_energy hb hN]
  exact destandardize (⟨0,hN⟩:Fin N) (column b a) (w.2 (loc a j))

end
end OddSpin.HJ


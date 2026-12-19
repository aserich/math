module

public import OddSpin.HjRows

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

/-! Encode six axis spins by a pattern and one sign at each blank. -/
variable {N : ℕ}

def signal (a : Fin 5) : ℝ := if a = 1 then 1 else if a = 2 then -1 else 0
def other (a : Fin 5) : ℝ := if a = 3 then 1 else if a = 4 then -1 else 0
def phase (a : Bool) : ℝ := if a then 1 else -1

theorem signal_sq (a : Fin 5) : signal a ^ 2 = leftFlag a := by
  fin_cases a <;> norm_num [signal,leftFlag]
theorem other_sq (a : Fin 5) : other a ^ 2 = rightFlag a := by
  fin_cases a <;> norm_num [other,rightFlag]

def enumerate (a : Pattern N) : {i // a i = 0} ≃ Fin (nFree a) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; simp [nFree,blank,Finset.sum_boole])
def loc (a : Pattern N) (j : Fin (nFree a)) := ((enumerate a).symm j).val
theorem loc_injective (a : Pattern N) : Function.Injective (loc a) :=
  Subtype.val_injective.comp (enumerate a).symm.injective

abbrev Choice (a : Pattern N) := Fin (nFree a) → Bool
abbrev Spins (N : ℕ) := (a : Pattern N) × Choice a
def fresh (a : Pattern N) (s : Choice a) (i : Fin N) :=
  if h : a i = 0 then phase (s (enumerate a ⟨i,h⟩)) else 0

theorem fresh_loc (a : Pattern N) (s : Choice a) (j : Fin (nFree a)) :
    fresh a s (loc a j) = phase (s j) := by
  rw [fresh, dite_eq_left (show a (loc a j) = 0 from ((enumerate a).symm j).property)]
  exact congrArg (fun t => phase (s t)) ((enumerate a).apply_symm_apply j)

theorem fresh_sum (a : Pattern N) (s : Choice a) (W : Fin N → ℝ) :
    ∑ i, W i * fresh a s i = ∑ j, W (loc a j) * phase (s j) := by
  rw [← (enumerate a).sum_comp (fun j => W (loc a j) * phase (s j))]
  let f (i : Fin N) := W i * fresh a s i
  have he (i : {i // a i = 0}) :
      W (loc a (enumerate a i)) * phase (s (enumerate a i)) = f i := by
    rw [←fresh_loc]
    simp [loc,f]
  simp_rw [he]
  change ∑ i, f i = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => a i = 0) f]
  have ez (i : {i // ¬ a i = 0}) : f i = 0 := by simp [f,fresh,i.property]
  simp only [ez, Finset.sum_const_zero,add_zero]

end
end OddSpin.HJ


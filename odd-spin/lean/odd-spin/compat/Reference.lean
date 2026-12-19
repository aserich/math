-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Game

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


variable {p b L N : ℕ}

theorem finite_game (R : Rate p) (F : Table κ p) {B ε : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (hn : 0 < N) (hm : 0 < b)
    (h : MoveProperty L N (2*B*b) (2*B) F ε) (q : Hierarchy (L+1)) :
    ∃ M : Menu L p, graph R F N b ≤ (N:ℝ) * (game (density R b) F q M + (density R b:ℝ)*ε) +
      3*scoreScale N + 2*B*b*R.u^2 := by
  obtain ⟨xs,hx,hu⟩ := finite_upper R F hb hf hn h q
  rw [terminal_endpoint R F hn hx] at hu
  have he := hx.length
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  have hl : (xs.map Prod.snd).length = N*b := by rw [List.length_map,he]
  have hw : 0 < (xs.map Prod.snd).length := by rw [hl]; exact Nat.mul_pos hn hm
  let M := empirical _ hw
  refine ⟨M,?_⟩
  have hk := (abs_le.mp (empirical_site R F hb hf hn _ hw hl)).2
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn'] at hk
  have hf' : (N:ℝ) * ((intensity p (density R b):ℝ) * fieldVal F q M) =
      R.u * charge F q xs := by
    rw [intensity_coe,empirical_field,he,Nat.cast_mul]
    field_simp
  have hd : (density R b:ℝ) = R.r*b := rfl
  change _ ≤ (N:ℝ) * (siteVal (density R b) F M - _ * fieldVal F q M +
    (density R b:ℝ)*edge F q + _ * ε) + _ + _
  rw [hd]
  unfold M at *
  linarith

#print axioms finite_game

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

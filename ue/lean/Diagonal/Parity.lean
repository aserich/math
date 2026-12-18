module
public import Diagonal.Statement

@[expose] public section
namespace UE.Statement
open Real Finset Filter Topology
open scoped Classical
noncomputable section
variable {k n m : ℕ}

def evenRow (_ : Unit) (x : Fin k → Fin 2) : Prop := ∑ i, x i = 0

theorem evenRow_ue (u : Unit) (i : Fin k) (x : Fin k → Fin 2) :
    ∃! a, evenRow u (Function.update x i a) := by
  simp only [evenRow,sum_update_of_mem (mem_univ i)]
  exact ⟨_,sub_add_cancel 0 _,fun _ h => eq_sub_of_add_eq h⟩

theorem symmetric_one {D : Finset (Fin n → Fin 2)} (hD : D.Nonempty)
    (hs : ∀ z ∈ D, (fun i => 1 - z i) ∈ D) :
    averageTV D 1 = 0 := by
  let flip (z : Fin n → Fin 2) := fun i => 1 - z i
  have inv : Function.Involutive flip := fun z => by funext i; simp [flip]
  have h (I : Fin 1 → Fin n) (v : Fin 1 → Fin 2) :
      |((D.filter (fun z => z ∘ I = v)).card:ℝ) / D.card -
        ((Fintype.card (Fin 2):ℝ)^1)⁻¹| = 0 := by
    let P (z : Fin n → Fin 2) := z ∘ I = v
    have pe (z : Fin n → Fin 2) : P z ↔ z (I 0) = v 0 := by
      exact ⟨fun he => congrFun he 0, fun he => funext (fun j => by
        rw [Subsingleton.elim j 0]; exact he)⟩
    have sc (z : Fin n → Fin 2) : P (flip z) ↔ ¬ P z := by
      rw [pe,pe]
      exact (by decide : ∀ a b : Fin 2, 1-a = b ↔ ¬a = b) _ _
    have hb : (D.filter P).card = (D.filter (fun z => ¬P z)).card := by
      refine card_bij (fun z _ => flip z) ?_ (fun _ _ _ _ he => inv.injective he) ?_
      · intro z hz
        obtain ⟨hh,hp⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hs z hh, fun h => (sc z).mp h hp⟩
      intro z hz
      obtain ⟨hh,hp⟩ := mem_filter.mp hz
      exact ⟨flip z,mem_filter.mpr ⟨hs z hh,(sc z).mpr hp⟩,inv z⟩
    have hd : (D.card:ℝ) = 2 * (D.filter P).card := by
      have hh := card_filter_add_card_filter_not (s:=D) P
      exact_mod_cast (show D.card = 2 * (D.filter P).card by omega)
    rw [abs_eq_zero,sub_eq_zero,div_eq_iff (by exact_mod_cast (card_pos.mpr hD).ne'),
      Fintype.card_fin,hd]
    change ((D.filter P).card:ℝ) = _
    push_cast
    ring
  simp only [averageTV,h,sum_const_zero,zero_div]

/-- At every size the one-location marginal of homogeneous even-arity parity is uniform.
    This holds for every wiring, even with repeated slots and repeated constraints. -/
theorem parity_one (hk : Even k) (X : Instance Unit n m k) :
    (solutions evenRow X).Nonempty ∧ averageTV (solutions evenRow X) 1 = 0 := by
  have hh : (solutions evenRow X).Nonempty :=
    ⟨fun _ => 0,by simp [solutions,evenRow]⟩
  refine ⟨hh,symmetric_one hh ?_⟩
  intro z hz
  simp only [solutions,mem_filter,mem_univ,true_and,evenRow,Function.comp_apply] at hz ⊢
  intro i
  have he : ∑ _ : Fin k, (1:Fin 2) = 0 := by
    rcases hk with ⟨d,rfl⟩
    rw [sum_const,card_univ,Fintype.card_fin,add_smul,← smul_add,show (1:Fin 2)+1=0 by decide,smul_zero]
  rw [sum_sub_distrib,hz i,he,sub_zero]

end
end UE.Statement

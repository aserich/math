module
public import Bethe.Separate

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph Channel
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}


variable {j : G.V}

theorem factor_eq (h : G.link e i j) (ha : ¬G.conn A i j) :
    M.factor e A = same M.c (M.clr i A) (M.clr j A) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [factor,ratio,ite_eq_right ha];rfl
  rw [factor,ratio,ite_eq_right (show ¬G.conn A (G.left e) (G.right e) from fun a => ha a.symm),
    same_symm]
  rfl

theorem pair_color (hc : 0 < M.c) (s t : ℝ) :
    same M.c (spin M.c s) (spin M.c t) * spin M.c (s+t) = spin M.c s * spin M.c t := by
  unfold same spin
  rw [exp_add]
  field_simp
  ring

theorem merge_color (h : G.link e i j) (ha : ¬G.conn A i j) :
    M.factor e A * M.clr i (insert e A) = M.clr i A * M.clr j A := by
  have hi : i ∈ G.comp A (G.left e) ∪ G.comp A (G.right e) := by
    rcases h.ends.1 with h|h
    · exact mem_union_left _ (mem_comp.mpr (h ▸ conn.refl _))
    exact mem_union_right _ (mem_comp.mpr (h ▸ conn.refl _))
  have hh : G.comp (insert e A) i = G.comp A i ∪ G.comp A j := by
    rw [comp_insert_of_inside hi]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact union_comm _ _
  rw [M.factor_eq h ha]
  unfold clr color
  rw [hh,sum_union (comp_disjoint ha)]
  exact M.pair_color M.hc _ _

theorem factor_av (h : G.link e i j) (ha : ¬G.conn F i j) :
    (M.law F ∅).E (M.factor e) = same M.c (M.plusMean i F ∅) (M.plusMean j F ∅) := by
  have ht : (M.law F ∅).E (M.factor e) =
      (M.law F ∅).E (fun A => same M.c (M.clr i A) (M.clr j A)) := by
    apply M.law_eq
    intro A hA; rw [union_empty];exact M.factor_eq h fun a => ha (a.mono hA)
  rw [ht]
  simp only [same,div_eq_mul_inv,sub_mul,mul_sub,one_mul,mul_one,Dist.add,Dist.right,Dist.sub,
    Dist.const,M.clr_independent ha]
  rfl

theorem cleared (p : Finset G.E → ℝ) (he : e ∉ F) :
    (M.law (insert e F) ∅).E p * (1 + M.w e * (M.law F ∅).E (M.factor e)) =
    (M.law F ∅).E p + M.w e * (M.law F ∅).E (fun A => M.factor e A * p (insert e A)) := by
  apply mul_right_cancel₀ (M.part_pos F ∅).ne'
  rw [mul_assoc,add_mul,one_mul,mul_assoc,← pin_part,← part_insert _ _ he,
    M.split_E ∅ he,M.closed ∅ he,chance,add_mul,mul_right_comm,mul_right_comm _ ((M.law F (insert e ∅)).E p),
    div_mul_cancel₀ _ (M.part_pos _ _).ne',div_mul_cancel₀ _ (M.part_pos _ _).ne',
    add_mul,mul_assoc (M.w e) _ (M.part F ∅),← M.pin_E e F ∅ p]
  ring

theorem bridge_mean (h : G.link e i j) (ha : ¬G.conn F i j) :
    M.plusMean i (insert e F) ∅ * Channel.M M.c (M.w e) (M.plusMean i F ∅) (M.plusMean j F ∅) =
    M.plusMean i F ∅ * plus (M.w e) (M.plusMean j F ∅) := by
  have he : e ∉ F := fun hh => ha (h.conn hh)
  have ht : (M.law F ∅).E (fun A => M.factor e A * M.clr i (insert e A)) =
      (M.law F ∅).E (fun A => M.clr i A * M.clr j A) := by
    apply M.law_eq
    intro A hA; rw [union_empty];exact M.merge_color h fun a => ha (a.mono hA)
  have hh := M.cleared (M.clr i) he
  rw [M.factor_av h ha,ht,M.clr_independent ha] at hh
  exact hh.trans (by unfold plus plusMean;ring)

theorem mean_lt (i : G.V) (F H : Finset G.E) : M.plusMean i F H < 1 := by
  obtain ⟨A,_,h⟩ := exists_max_image (univ : Finset (Finset G.E)) (M.clr i) univ_nonempty
  exact ((M.law F H).mono (g:=fun _ => M.clr i A) (fun B => h B (mem_univ _))).trans_lt
    (by rw [Dist.const];exact spin_lt M.hc _)

def localField (F : Finset G.E) (i : G.V) := logOdds M.c (M.plusMean i F ∅)

theorem local_spin (F : Finset G.E) (i : G.V) : spin M.c (M.localField F i) = M.plusMean i F ∅ :=
  spin_odds M.hc ((M.plus_allowed i F ∅).pos M.hc) (M.mean_lt i F ∅)

theorem bridge_field (h : G.link e i j) (ha : ¬G.conn F i j) :
    M.localField (insert e F) i = M.localField F i + g M.c (M.w e) (M.localField F j) := by
  apply (spin_strict M.hc).injective
  rw [local_spin,g_shift M.hc (M.hw _),local_spin]
  apply mul_right_cancel₀ (Channel.pos M.hc (M.hw e) ((M.plus_allowed i F ∅).unit M.hc)
    ((M.plus_allowed j F ∅).unit M.hc)).ne'
  have ht := spin_shift M.hc (M.hw e) ((M.plus_allowed j F ∅).unit M.hc) (M.localField F i)
  rw [local_spin] at ht
  exact (M.bridge_mean h ha).trans ht.symm

end
end Bethe.Model

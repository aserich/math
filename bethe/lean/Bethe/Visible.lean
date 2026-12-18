module
public import Bethe.Score

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Graph
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}


variable {δ c W : ℝ} {k d : ℕ} {S : Finset G.V} {P : Paint} {Q : Palette}


def flags (F : Finset G.E) : M.unroll.Mask :=
  ⟨fun _ i => flagged F i,fun _ => measurableSet_setOfPred.mpr measurable_const,by
    intro w i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    change flagged F (number y) ↔ flagged F (G.stepBack w (number y))
    rw [G.stepBack_num w y,flagged_num,flagged_num,fst_rev]⟩

def display (P : Paint) (F : Finset G.E) :=
  M.tint P (fun e => number (P.mark (M.w e),decide (e ∈ F)))

theorem flags_respect (P : Paint) (F H : Finset G.E) :
    Tree.Ink.Respects (M.display P F) (M.display P H) P 0 (M.flags F) (M.flags H) := by
  refine ⟨fun _ _ h => h,?_⟩
  intro v u i hi j hj hh
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  have he := (Tree.Ink.face_iff.mp hh).1
  dsimp only [display,tint] at he
  rw [portShade_num,portShade_num,number_inj.eq_iff,Prod.mk.injEq] at he
  change P.mark (M.portWeight (number x)) = P.mark (M.portWeight (number y)) ∧
    (flagged F (number x) ↔ flagged H (number y))
  rw [portWeight_num,portWeight_num,flagged_num,flagged_num]
  exact ⟨he.1,by simpa using he.2⟩

theorem flag_totals (ht : M.unroll.Exact Q)
    (h : (M.display Q.toPaint F).node (k+1) v = (M.display Q.toPaint H).node (k+1) u) :
    (M.grove F).count k v = (M.grove H).count k u ∧
      (M.grove F).load k v = (M.grove H).load k u := by
  have hh : (M.display Q.toPaint F).node (0+k+1) v =
      (M.display Q.toPaint H).node (0+k+1) u := by rwa [zero_add]
  exact Tree.match_totals ((M.flags F).exact ht) ((M.flags H).exact ht)
    ((M.flags_respect _ F H).filtered hh)

theorem merge_arg (ht : M.unroll.Exact Q) (hδ : 0 ≤ δ)
    (hg : G.Clean k) (hK : log (1+M.c) ≤ δ*k)
    (h : (M.display Q.toPaint F).node (k+1) v = (M.display Q.toPaint H).node (k+1) u)
    {x t : ℝ} (hx : 0 ≤ x) (ht' : 0 ≤ t) :
    mergeTerm M.c (M.totalField F v) (δ*(G.comp F v).card) x t =
      mergeTerm M.c (M.totalField H u) (δ*(G.comp H u).card) x t := by
  obtain ⟨hc,hl⟩ := M.flag_totals ht h
  obtain ⟨hf,hs⟩ := M.grove_window (hg v) F
  obtain ⟨hh,hs'⟩ := M.grove_window (hg u) H
  have he : (G.comp F v).card < k ↔ (G.comp H u).card < k :=
    hf.symm.trans ((iff_of_eq (congrArg (fun z : ℝ≥0∞ => z < k) hc)).trans hh)
  by_cases hv : (G.comp F v).card < k
  · have hn := he.mp hv
    have hc' : (G.comp F v).card = (G.comp H u).card :=
      Nat.cast_injective (R:=ℝ≥0∞) ((hs hv).1.symm.trans (hc.trans (hs' hn).1))
    have ht'' := (hs hv).2.symm.trans ((congrArg ENNReal.toReal hl).trans (hs' hn).2)
    rw [hc',ht'']
  have hn := mt he.mpr hv
  rw [merge_free M.hc (M.field_nn _ _) hx (hK.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_lt.mp hv)) hδ)) ht',
    merge_free M.hc (M.field_nn _ _) hx (hK.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_lt.mp hn)) hδ)) ht']

theorem merge_pair (ht : M.unroll.Exact Q) (hδ : 0 ≤ δ)
    (hg : G.Clean k) (hK : log (1+M.c) ≤ δ*k)
    (h : (M.display Q.toPaint F).node (k+1) v = (M.display Q.toPaint H).node (k+1) u)
    {x y : G.V} (h' : (M.display Q.toPaint F).node (k+1) x = (M.display Q.toPaint H).node (k+1) y) :
    M.mergeAt δ F v x = M.mergeAt δ H u y := by
  rw [mergeAt,mergeAt,M.merge_arg ht hδ hg hK h (M.field_nn _ _) (by positivity),
    merge_symm,M.merge_arg ht hδ hg hK h' (M.field_nn _ _) (by positivity),merge_symm]

theorem scored_local (ht : M.unroll.Exact Q) (hδ : 0 ≤ δ)
    (hg : G.Clean k) (hK : log (1+M.c) ≤ δ*k) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ e, |log (M.w e)| ≤ L) :
    LocalCost (M.frame Q.toPaint) (M.scored δ ∘ active) (k+1) (L+2*log (1+M.c)) := by
  have hh := log_nonneg (le_add_of_nonneg_right M.hc.le : 1 ≤ 1+M.c)
  apply binary_local _ _ _ _ (by positivity)
  · exact fun _ e he => (M.scored_abs hδ he).trans (add_le_add (hl e) le_rfl)
  intro e f σ he F H hf hh ha
  change M.aligns Q.toPaint (k+1) e f σ at he
  rw [M.scored_clean hδ hg hK hf,M.scored_clean hδ hg hK hh]
  have hw : M.w e = M.w f := by
    have he' := ht.weight_eq ht (v:=G.left e) (u:=G.left f) (i:=number (e,true)) (j:=number (f,true))
    change (Q.mark (M.portWeight _) = Q.mark (M.portWeight _)) → M.portWeight _ = M.portWeight _ at he'
    simpa only [portWeight_num] using he' (by simpa only [portWeight_num] using he.main.1)
  have hc : M.signal (M.display Q.toPaint F) (k+1) e = M.signal (M.display Q.toPaint H) (k+1) f := by
    refine he.map (fun _ _ h => h) ?_
    intro a h₀ h₁
    rw [display,display,shade_tint,shade_tint,h₁]
    simp only [ha a h₀]
  rw [hw]
  congr 1
  rcases (M.signal_iff.mp hc).2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact M.merge_pair ht hδ hg hK h₁ h₂
  rw [M.mergeAt_swap δ H]
  exact M.merge_pair ht hδ hg hK h₁ h₂

end
end Bethe.Model

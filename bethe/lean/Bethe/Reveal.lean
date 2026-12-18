module
public import Bethe.Sensitivity

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}

theorem compare_revealed {p q : Finset G.E → ℝ} (h : Disjoint B F)
    (he : ∀ Y ⊆ B, (M.law F (Y ∪ H)).E p = (M.law F (Y ∪ H)).E q) :
    (M.law (B ∪ F) H).E p = (M.law (B ∪ F) H).E q := by
  induction B using Finset.induction_on generalizing H with
  | empty => simpa using he ∅ (empty_subset _)
  | @insert e B hn ih =>
    rw [disjoint_insert_left] at h
    have hx : e ∉ B ∪ F := by simp [hn,h.1]
    rw [insert_union,M.split_E H hx,M.split_E H hx]
    rw [ih h.2 (fun Y hy => he Y (Subset.trans hy (subset_insert ..)))]
    have ha : (M.law (B ∪ F) (insert e H)).E p = (M.law (B ∪ F) (insert e H)).E q := by
      apply ih h.2
      intro Y hy
      rw [union_insert,← insert_union]
      exact he _ (insert_subset_insert e hy)
    rw [ha]

def view (F H D : Finset G.E) (p : Finset G.E → ℝ) (Y : Finset G.E) :=
  (M.law (F \ D) ((Y ∩ D) ∪ H)).E p

theorem tower (F H D : Finset G.E) (p : Finset G.E → ℝ) {K : Finset G.E}
    (hHK : H ⊆ K) (hKH : K ⊆ D ∪ H) :
    (M.law F K).E (M.view F H D p) = (M.law F K).E p := by
  let q := M.view F H D p
  have hd : Disjoint (F ∩ D) (F \ D) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hr : (M.law (F ∩ D ∪ F \ D) K).E q = (M.law (F ∩ D ∪ F \ D) K).E p := by
    apply M.compare_revealed hd
    intro Y hY
    trans (M.law (F \ D) (Y ∪ K)).E (fun _ => (M.law (F \ D) (Y ∪ K)).E p)
    · apply M.law_eq
      intro A hA
      have hh : (A ∪ (Y ∪ K)) ∩ D ∪ H = Y ∪ K := by
        ext e
        have ha : e ∈ A → e ∉ D := fun he => (mem_sdiff.mp (hA he)).2
        have hy : e ∈ Y → e ∈ D := fun he => (mem_inter.mp (hY he)).2
        have hk : e ∈ K → e ∈ D ∨ e ∈ H := fun he => mem_union.mp (hKH he)
        have h0 : e ∈ H → e ∈ K := fun he => hHK he
        simp only [mem_union,mem_inter]; tauto
      unfold q view
      rw [hh]
    exact Dist.const _ _
  rwa [show F ∩ D ∪ F \ D = F by ext; simp] at hr

def plusMean (i : G.V) (F H : Finset G.E) := (M.law F H).E (M.clr i)

theorem plus_allowed (i : G.V) (F H : Finset G.E) : Allowed M.c (M.plusMean i F H) :=
  (M.law F H).bounds (M.clr_allowed i)

def coeff (c : ℝ) := (1+2*(1+c))*c

theorem coeff_pos : 0 < coeff M.c := by unfold coeff; have := M.hc; positivity

def sensitivity (η : ℝ) (v : G.V) (r : ℕ) (e : G.E) :=
  coeff M.c * exp (-(η * ((r-level v e:ℕ):ℝ)))

theorem pin_influence (hη : 0 ≤ η) (hb : M.AtLeast η) (he : e ∈ shell v r)
    (hi : ¬ G.close v (r+1) i) (hF : Disjoint F (shell v r)) (H : Finset G.E) :
    M.plusMean i F (insert e H) ≤ M.plusMean i F H + M.sensitivity η v r e := by
  let a := M.tail η v r e
  let l := (M.law F H).E (M.factor e)
  have hl : 0 < l := (M.fac_mean _ _ _).pos M.hc
  have h0 : M.factor e H ≤ l := by
    refine ((M.law F H).const _).symm.trans_le ?_
    exact M.law_le (fun _ _ => ratio_mono M.hc M.hb e subset_union_right)
  have ht : (M.law F H).E (fun Y => M.factor e Y * M.clr i (insert e Y)) ≤
      (M.law F H).E (fun Y => l * M.clr i Y + 2*a + M.factor e Y*a) := by
    apply M.law_le
    intro A hA
    have hm := M.factor_change hη hb he (Disjoint.mono_left hA hF) H
    have hx := (M.clr_allowed i (A ∪ H)).unit M.hc
    have hy := (M.fac_bound e (A ∪ H)).unit M.hc
    have h1 := mul_le_mul_of_nonneg_left (M.clr_influence hη hb he hi (A ∪ H)) hy.1
    have h2 := mul_le_mul_of_nonneg_right (hm.trans (add_le_add h0 le_rfl)) hx.1
    have h3 := mul_le_of_le_one_right (show 0 ≤ 2*a from mul_nonneg (by norm_num)
      (M.tail_pos ..).le) hx.2
    unfold a at *
    linarith only [h1,h2,h3]
  rw [← pin_change,Dist.add,Dist.add,Dist.left,Dist.const,Dist.right] at ht
  have h1 : 1 ≤ l * (1+M.c) := (div_le_iff₀ (by have := M.hc; positivity : 0 < 1+M.c)).mp
    (M.fac_mean e F H).1
  have hs : M.sensitivity η v r e = (1+2*(1+M.c))*a := by rw [sensitivity,coeff,mul_assoc]; rfl
  have hd := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a from (M.tail_pos ..).le)
  apply le_of_mul_le_mul_left _ hl
  rw [hs]
  unfold plusMean
  unfold l at *
  linarith only [hd,ht]

end
end Bethe.Model

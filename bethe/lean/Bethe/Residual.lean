module
public import Bethe.FieldDecay

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}

def residual (G : Graph) (d R : ℕ) (c η : ℝ) :=
  ((d:ℝ)+1)*decay c*(G.badN (2*R+6)+G.n*exp (-(η*R/2)))

def piece (d R : ℕ) (η : ℝ) (i : G.V) := ((d:ℝ)+1)*decay M.c*
    ((if G.Bad (2*R+6) i then (1:ℝ) else 0) + exp (-(η*R/2)))

theorem piece_sum (d R : ℕ) (η : ℝ) : ∑ i, M.piece d R η i = residual G d R M.c η := by
  unfold piece residual
  rw [← Finset.mul_sum,sum_add_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul];rfl

def lossBlock (A : Finset G.E) (C : Finset G.V) :=
  log (exp (∑ i ∈ C, M.b i)+M.c) - M.blockValue A C

theorem lossBlock_eq (A : Finset G.E) (C : Finset G.V) :
    M.lossBlock A C = (((G.inner C).card:ℝ)+1-C.card)*M.blockH C +
      (((G.inner C ∩ A).card:ℝ)+1-C.card)*M.blockMinus C := by
  unfold lossBlock
  rw [site_spin M.hc]
  unfold blockValue chargeH blockMinus blockH blockField rootSpin;ring

theorem lossBlock_zero {C : Finset G.V} (hc : C ∈ G.comps A) (hi : i ∈ C)
    (hC : C.card ≤ R) (hg : ¬ G.Bad (2*R+6) i) : M.lossBlock A C = 0 := by
  have h := of_not_not hg
  rw [← (mem_block hc).mp hi] at hC ⊢
  have hs : G.comp A i ⊆ G.ball i (2*R+6) :=
    fun _ hu => mem_ball.mpr ((mem_ball.mp ((component_size _ _).2 hu)).mono (by omega))
  obtain ⟨h1,h2⟩ := forest_count h hs
  rw [lossBlock_eq]
  have e1 : ((G.inner (G.comp A i)).card:ℝ) + 1 = (G.comp A i).card := by exact_mod_cast h1
  have e2 : ((G.inner (G.comp A i) ∩ A).card:ℝ) + 1 = (G.comp A i).card := by exact_mod_cast h2
  simp [e1,e2]

theorem lossBlock_bound {d : ℕ} (hd : G.bounded d) {C : Finset G.V} (hc : C ∈ G.comps A) :
    M.lossBlock A C ≤ (C.card:ℝ)*((d:ℝ)+1)*decay M.c * exp (-((∑ i ∈ C, M.b i)/2)) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  let C := G.comp A i
  have h1 : ((G.inner C ∩ A).card:ℝ) ≤ (G.inner C).card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have h2 : ((G.inner C).card:ℝ) ≤ (C.card:ℝ)*d := by exact_mod_cast inner_bound hd C
  have h3 : 1 ≤ (C.card:ℝ) := by exact_mod_cast (show 1 ≤ C.card from comp_pos A i)
  have h4 : (C.card:ℝ) ≤ ((G.inner C ∩ A).card:ℝ)+1 := by exact_mod_cast (component_size A i).1
  have ha : ((G.inner C).card:ℝ)+1-C.card ≤ (C.card:ℝ)*(d+1:ℝ) := by linarith only [h2,h3]
  have hh : 0 ≤ M.blockH C := h_nn (spin_unit M.hc _)
  have ht : M.blockH C + |M.blockMinus C| ≤ decay M.c * exp (-((∑ j ∈ C,M.b j)/2)) :=
    field_decay M.hc (sum_nonneg (fun j _ => M.hb j))
  rw [lossBlock_eq]
  refine le_trans (b:=(C.card:ℝ)*((d:ℝ)+1)*(M.blockH C + |M.blockMinus C|)) ?_ ?_
  · rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right ha hh) ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self (M.blockMinus C)) (sub_nonneg.mpr h4)).trans
      (mul_le_mul_of_nonneg_right ((sub_le_sub (add_le_add h1 le_rfl) le_rfl).trans ha) (abs_nonneg _))
  rw [mul_assoc _ (decay M.c)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem lossBlock_each {d : ℕ} (hd : G.bounded d) (hη : 0 < η) (hb : M.AtLeast η)
    (R : ℕ) {C : Finset G.V} (hc : C ∈ G.comps A) (hi : i ∈ C) :
    M.lossBlock A C ≤ C.card * M.piece d R η i := by
  have hp := decay_pos M.hc
  by_cases h : C.card ≤ R ∧ ¬ G.Bad (2*R+6) i
  · rw [M.lossBlock_zero hc hi h.1 h.2]
    unfold piece; split <;> positivity
  refine (M.lossBlock_bound hd hc).trans ?_
  unfold piece
  rw [← mul_assoc (C.card:ℝ),← mul_assoc (C.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · have hh : 0 ≤ ∑ j ∈ C, M.b j := sum_nonneg (fun _ _ => M.hb _)
    exact (exp_le_one_iff.mpr (by linarith)).trans (le_add_of_nonneg_right (exp_pos _).le)
  next hn =>
    have hr := lt_of_not_ge (fun hR => h ⟨hR,hn⟩)
    have hh := sum_le_sum (s:=C) (fun j _ => hb j)
    rw [sum_const,nsmul_eq_mul,mul_comm] at hh
    rw [zero_add]
    exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr.le) hη.le).trans hh) (by norm_num)))

theorem residual_bound {d : ℕ} (hd : G.bounded d) (hη : 0 < η) (hb : M.AtLeast η)
    (R : ℕ) (A : Finset G.E) :
    log (M.part ∅ A) + M.pins A ≤ M.localValue ∅ A + residual G d R M.c η := by
  have hh : ∑ C ∈ G.comps A, M.lossBlock A C ≤ residual G d R M.c η := by
    rw [sum_components,← M.piece_sum]
    exact sum_le_sum fun i _ => (div_le_iff₀ (by exact_mod_cast comp_pos A i :
      0 < ((G.comp A i).card : ℝ))).mpr ((M.lossBlock_each hd hη hb R (comp_mem A i)
        (mem_comp.mpr (.refl _))).trans_eq (mul_comm ..))
  unfold lossBlock at hh
  rw [sum_sub_distrib] at hh
  rw [M.local_empty,part_empty,clusters,log_prod (fun _ _ => by have := M.hc; positivity)]
  linarith only [hh]

end
end Bethe.Model

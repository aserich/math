module
public import Bethe.Restrict

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}


variable {S : Finset G.V} {x : G.V → ℝ}

def retain (F : Finset G.E) : Model (G.keepEdges F) where
  c := M.c
  b := M.b
  w e := M.w e.val
  hc := M.hc
  hb := M.hb
  hw e := M.hw e.val

theorem retain_pressure (F : Finset G.E) :
    (M.retain F).pressure = subP M.c M.b M.w F := by
  change (G.keepEdges F).P M.c M.b (fun e => M.w e.val) = _
  rw [P,sub_Z,subP,sub_sum F (fun e => log (1+M.w e))]

def valOn (F : Finset G.E) (x : G.V → ℝ) :=
  (G.bulk M.c M.b x + ∑ e ∈ F, K M.c (M.w e) (x (G.left e)) (x (G.right e))) / G.n

theorem retain_value (F : Finset G.E) (x : G.V → ℝ) :
    (G.keepEdges F).value M.c M.b (M.retain F).w x = M.valOn F x := by
  rw [value,valOn,← sub_sum F]
  rfl

theorem valOn_le (F : Finset G.E) (hx : Trial (G:=G) M.c x) :
    M.valOn F x ≤ subP M.c M.b M.w F := by
  have h := lower_partial M.hc M.hb M.hw hx F
  unfold valOn subP K
  rw [sum_sub_distrib,← add_sub_assoc]
  exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) G.n_pos.le

theorem bethe_retain (F : Finset G.E) : M.bethe ≤ (M.retain F).bethe := by
  refine B_le M.hc fun x hx => le_trans ?_ (le_B (G:=G.keepEdges F) M.hc M.hb (M.retain F).hw hx)
  change _ ≤ (G.keepEdges F).value M.c M.b (M.retain F).w x
  rw [M.retain_value F,value,valOn]
  refine div_le_div_of_nonneg_right (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonpos (subset_univ _) ?_)) G.n_pos.le
  exact fun e _ _ => (K_bounds M.hc (M.hw e) (hx _) (hx _)).2

theorem delete_bound (F : Finset G.E) (h : ∀ e, e ∉ F → G.left e ∈ S ∧ G.right e ∈ S) :
    subP M.c M.b M.w F ≤ M.pressure + (S.card:ℝ)/G.n * log (1+M.c) :=
  (M.delete_pressure F (fun e he => h e (mem_sdiff.mp he).2)).2

variable {m : ℕ} [NeZero m]

theorem valOn_lift (σ : G.Sheets m) (F : Finset G.E) (x : G.V → ℝ) :
    (M.lifted σ).valOn (F ×ˢ univ) (x ∘ Prod.fst) = M.valOn F x := by
  rw [valOn,lift_n,valOn,bulk,bulk,sum_product]
  simp only [lift,lifted,Fintype.sum_prod_type,Function.comp_apply,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  rw [← mul_add,mul_comm G.n,mul_div_mul_left _ _ hn]

theorem retain_lift_bound (hs : EndsIn (G:=G) (univ \ F) S) (σ : G.Sheets m) :
    (M.retain F).bethe ≤ (M.lifted σ).pressure + (S.card:ℝ)/G.n * log (1+M.c) := by
  have h := (M.lifted σ).delete_bound (F ×ˢ univ) (S:=S ×ˢ univ) (by
    rintro ⟨e,i⟩ he
    have he' : e ∈ univ \ F := by simpa using he
    exact ⟨mem_product.mpr ⟨(hs _ he').1,mem_univ _⟩,mem_product.mpr ⟨(hs _ he').2,mem_univ _⟩⟩)
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  rw [card_product,card_univ,Fintype.card_fin,Nat.cast_mul,lift_n,mul_div_mul_right _ _ hn] at h
  refine B_le (M.retain F).hc fun x hx => ?_
  change (G.keepEdges F).value M.c M.b (M.retain F).w x ≤ _
  rw [M.retain_value,← M.valOn_lift σ]
  exact ((M.lifted σ).valOn_le _ (x:=x ∘ Prod.fst) (fun z => hx z.1)).trans h

theorem retain_bound (hs : EndsIn (G:=G) (univ \ F) S) :
    (M.retain F).bethe ≤ M.bethe + (S.card:ℝ)/G.n * log (1+M.c) := by
  rw [M.cover_inf,← sub_le_iff_le_add]
  refine le_csInf ⟨_,0,fun _ => Equiv.refl _,rfl⟩ ?_
  rintro _ ⟨n,σ,rfl⟩
  exact sub_le_iff_le_add.mpr (M.retain_lift_bound hs σ)

end
end Bethe.Model

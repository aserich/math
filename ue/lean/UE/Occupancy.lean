module
public import UE.Sampling

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

structure Flat (P : UE.Dist V) (n : ℕ) : Prop where
  pos : 0 < n
  flat : ∀ i, P i = 0 ∨ P i = (n:ℝ)⁻¹

omit [DecidableEq V] in
theorem flat_unif [Nonempty V] : Flat (UE.Dist.uniform V) (Fintype.card V) :=
  ⟨Fintype.card_pos,fun _ => Or.inr rfl⟩

omit [Fintype V] in
theorem unary_le (y : Config V j) (S : Finset V) :
    grant (debit V 1) token y S ≤ (j:ℝ) - (univ.image y).card := by
  let T := univ.filter (fun i => y i ∉ S)
  have he : univ.image y ⊆ S ∪ T.image y := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases h : y i ∈ S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image_of_mem y (mem_filter.mpr ⟨hi,h⟩))
  have hs : (univ.image y).card ≤ S.card + T.card :=
    (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have ht : (∑ i, token (y i) S) + (T.card : ℝ) = j := by
    unfold T
    rw [← sum_boole,← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun i _ =>
      show token (y i) S + (if y i ∉ S then 1 else 0) = 1 by
        unfold token; split <;> simp_all) ?_
    simp
  rw [grant_apply,debit]
  have h' : ((univ.image y).card:ℝ) ≤ S.card + (T.card:ℝ) := by exact_mod_cast hs
  linarith

theorem unary_eq (y : Config V j) :
    peak (grant (debit V 1) token y) = (j:ℝ) - (univ.image y).card := by
  refine le_antisymm (peak_le (unary_le y)) ?_
  refine le_trans ?_ (to_peak _ (univ.image y))
  have he : ∀ i, y i ∈ univ.image y := fun i => mem_image_of_mem _ (mem_univ i)
  simp [grant_apply,debit,token,he]

theorem image_card (y : Config V j) :
    ((univ.image y).card:ℝ) = ∑ v, (1 - ∏ i, if v = y i then (0:ℝ) else 1) := by
  have he : ∀ v, 1 - (∏ i, if v = y i then (0:ℝ) else 1) =
      if v ∈ univ.image y then 1 else 0 := by
    intro v
    by_cases h : v ∈ univ.image y
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      rw [prod_eq_zero (mem_univ i) (by simp [hi]),ite_eq_left h]
      simp
    · have h' (i) : v ≠ y i := fun hv => h (mem_image.mpr ⟨i,mem_univ _,hv.symm⟩)
      simp [h,h']
  simp [he]

theorem miss_E (P : UE.Dist V) (v : V) (j : ℕ) :
    (iid P j).E (fun y => ∏ i, if v = y i then (0:ℝ) else 1) =
      (1-P v)^j := by
  rw [iid_mult P (fun u => if v = u then 0 else 1)]
  have he : P.E (fun u => if v = u then 0 else 1) = 1-P v := by
    rw [show (fun u => if v = u then (0:ℝ) else 1) =
        fun u => 1 - if v = u then (1:ℝ) else 0 by funext u; split <;> norm_num,
      Dist.sub,Dist.const]
    simp [Dist.E,mul_ite]
  rw [he]

theorem volume_initial (hp : Flat P n) (k j : ℕ) :
    volume P k 0 j = j - (n:ℝ) + n * (1-(n:ℝ)⁻¹)^j := by
  have hu : ∀ v, 1 - (1-P v)^j = P v * (n * (1 - (1-(n:ℝ)⁻¹)^j)) := by
    intro v
    rcases hp.flat v with he|he
    · simp [he]
    rw [he,← mul_assoc,inv_mul_cancel₀ (Nat.cast_pos.mpr hp.pos).ne',one_mul]
  simp only [volume,block,grant_zero,unary_eq,image_card,Dist.sub,Dist.const,
    Dist.sum,miss_E,hu,← Finset.sum_mul,Dist.one]
  ring

end
end UE


module
public import ModuleSAT.Tail

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

theorem Dist.supported (p : Dist X) {F : X → Prop} (h : ∀ i, 0 < p i → F i) :
    chance p F = 1 :=
  (eq_on_pos p (g := fun _ => 1) (fun i hi => keep (h i hi))).trans (p.const _)

theorem chance_E (p : Dist X) (F : X → Prop) : chance p F = p.E (fun i => mask (F i)) := rfl

theorem chance_image (p : Dist X) (f : X → Y) (F : Y → Prop) :
    chance (p.image f) F = chance p (fun i => F (f i)) :=
  Dist.image_E p f _

theorem chance_delta (p : Dist X) {F H : X → Prop} (h : ∀ i, 0 < p i → F i → H i) :
    chance p F ≤ chance p H :=
  on_pos p fun i hi => mask_mono (h i hi)

theorem chance_boole {I : Type} (p : Dist X) {F : X → Prop} (J : Finset I)
    (H : I → X → Prop) (h : ∀ x, F x → ∃ i ∈ J, H i x) :
    chance p F ≤ ∑ i ∈ J, chance p (H i) := by
  unfold chance
  rw [← p.sum J (fun x i => mask (H i x))]
  apply p.mono
  intro x
  by_cases hx : F x
  · obtain ⟨i,hi,he⟩ := h x hx
    refine le_trans ?_ (single_le_sum (f := fun i => mask (H i x)) (fun _ _ => mask_nn _) hi)
    rw [keep hx,keep he]
  rw [drop hx];exact sum_nonneg fun _ _ => mask_nn _

theorem chance_below (p : Dist X) {F : X → Prop} {g : X → ℝ} (h : ∀ i, 0 ≤ g i)
    (hh : ∀ i, 0 < p i → F i → a ≤ g i) :
    chance p F * a ≤ p.E g := by
  rw [chance,← Dist.right]
  apply on_pos
  intro i hi
  by_cases he : F i
  · simpa only [keep he,one_mul] using hh i hi he
  rw [drop he,zero_mul]
  exact h i

theorem iid_multiply (p : Dist X) (k : ℕ) (f : X → ℝ) :
    ((iid p k).E fun x => ∏ i, f (x i)) = p.E f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iid_succ,pow_succ']
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Dist.left,ih,Dist.right]

theorem iid_every (p : Dist X) (k : ℕ) (F : X → Prop) :
    chance (iid p k) (fun x => ∀ i, F (x i)) = chance p F ^ k := by
  simp only [chance,mask_all]
  exact iid_multiply p k (fun x => mask (F x))

def given (p : Dist X) (H : X → Prop) : Dist X :=
  if h : 0 < chance p H then
    ⟨fun i => p i * mask (H i) / chance p H,
      fun i => div_nonneg (mul_nonneg (p.nn _) (mask_nn _)) h.le,by
        rw [← Finset.sum_div];exact div_self h.ne'⟩
  else p

theorem given_apply {H : X → Prop} (hh : 0 < chance p H) (i : X) :
    given p H i = p i * mask (H i) / chance p H := by rw [given,dite_eq_left hh]

theorem iid_given {H : X → Prop} (hh : 0 < chance p H) (m : ℕ) :
    iid (given p H) m = given (iid p m) (fun x => ∀ i, H (x i)) := by
  have he : 0 < chance (iid p m) (fun x => ∀ i, H (x i)) := by
    rw [iid_every];exact pow_pos hh _
  apply Dist.ext
  intro z
  rw [given_apply he,iid_every,mask_all]
  change (∏ i, given p H (z i)) = (∏ i, p (z i)) * _ / _
  simp [given_apply hh,prod_div_distrib,prod_mul_distrib]

theorem given_E {H : X → Prop} (hh : 0 < chance p H) (f : X → ℝ) :
    chance p H * (given p H).E f = p.E (fun x => mask (H x) * f x) := by
  rw [Dist.E,Dist.E,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [given_apply hh]
  field_simp

theorem given_le {H : X → Prop} (hh : 0 < chance p H) {f : X → ℝ} (hf : ∀ i, 0 ≤ f i) :
    chance p H * (given p H).E f ≤ p.E f := by
  rw [given_E hh]
  exact p.mono fun i => mul_le_of_le_one_left (hf _) (mask_le _)

end
end ModuleSAT


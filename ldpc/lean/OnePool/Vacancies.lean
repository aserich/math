module
public import OnePool.BinaryPin

@[expose] public section
open Real Selection Sockets Finset Filter Topology MeasureTheory
noncomputable section
namespace Codes.Pinning

abbrev Matching (X : Type) := Deck (fun _ : X => ())

variable {X I Z : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype Z]
variable {n N : ℕ} [NeZero n] {a b C δ ε D : ℝ} {S : Finset X} {s : I → X}
  {p : Selection.Dist (Config Bool n)} {L : Matching X → Rate (Config Bool n)}
  {owner : X → Fin n} {J : Rate (Z × (I → Bool))}

/-- Vacant positions are slots of the matching. Multiple slots can
end at the same bit. -/
def slotLaw (h : S.Nonempty) : Selection.Dist X :=
  ⟨fun x => if x ∈ S then (S.card:ℝ)⁻¹ else 0,
    fun x => by dsimp only; split <;> positivity,by
      have hh : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
      rw [← sum_filter]
      simp [hh]⟩

theorem multiplicity {u : X → Fin n} (h : S.Nonempty) (hV : δ * n ≤ (S.card:ℝ))
    (hδ : 0 < δ)
    (hu : ∀ i, ((S.filter fun x => u x = i).card:ℝ) ≤ D) (i : Fin n) :
    (slotLaw h).image u i ≤ (D / δ) * uni n i := by
  have hn := cast_pos n
  have hp := mul_pos hδ hn
  have he : uni n i = (n:ℝ)⁻¹ := by
    change (Fintype.card (Fin n):ℝ)⁻¹ = _
    rw [Fintype.card_fin]
  have hw : (slotLaw h).image u i =
      ((S.filter fun x => u x = i).card:ℝ) / S.card := by
    have hi := Selection.Dist.image_E (slotLaw h) u (fun j => if j = i then 1 else 0)
    simp only [Selection.Dist.E,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at hi
    rw [hi]
    change (∑ x : X, if u x = i then (if x ∈ S then (S.card:ℝ)⁻¹ else 0) else 0) = _
    rw [← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
    congr 3
    ext x; simp [and_comm]
  rw [hw,he,div_eq_mul_inv D,mul_assoc,← mul_inv,← div_eq_mul_inv]
  exact div_le_div₀ (le_trans (Nat.cast_nonneg _) (hu i)) (hu i) hp hV

omit [DecidableEq X] in
theorem fresh (p q : Selection.Dist X) (r : Selection.Dist Z) :
    diff (r.prod p) (r.prod q) = diff p q := by
  simp only [diff,Fintype.sum_prod_type,Selection.Dist.prod_apply,← mul_sub,abs_mul,
    abs_of_nonneg (r.nn _),← mul_sum,← sum_mul,r.one,one_mul]

theorem uniform_gain (hb : 1 ≤ b) (he : 0 < ε) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ {J : Rate (Z × (I → Bool))}, Chan J b →
      ∀ r : Selection.Dist Z,
      (∀ p, |gain J (r.prod p)| ≤ C) ∧
      ∀ p q, |gain J (r.prod p) - gain J (r.prod q)| ≤ ε + a*diff p q := by
  obtain ⟨c,hc,hh⟩ := phi_modulus b he
  obtain ⟨A,hA,hB⟩ := phi_cap b
  refine ⟨A,c*b,hA.le,mul_nonneg hc (zero_le_one.trans hb),fun {J} l r =>
    ⟨fun p => by rw [abs_of_nonneg (l.gain_nn _)]; exact l.gain_le hB _,?_⟩⟩
  intro p q
  rw [← fresh p q r,gain,gain,← l.sub (ridge_v _) (ridge_v _)]
  refine (Supports.bound l.supp l.toRules ((ridge_v _).sub (ridge_v _)) ?_).trans_eq
    (by rw [l.unit,mul_one])
  intro v hv
  rw [mul_assoc]
  exact (hh _ ((r.prod p).bounds hv) _ ((r.prod q).bounds hv)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (diff_E _ _ (box_abs hv)) hc))

end Codes.Pinning

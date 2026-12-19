module

public import Capacity.Limit

/-! Fixed-alphabet compound channels. The same decoded function,
including its training stage, works for every transition table. -/
@[expose] public section
namespace Capacity
open Filter Finset
noncomputable section

namespace MAC

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]
    {Y : Type} [Fintype Y]

def tables (G : Table X Y → Prop) : Class X :=
  fun W ↦ ∃ w,G w ∧ W = Ch.table w

def Unknown (G : Table X Y → Prop) (R : ι → ℝ) :=
  (∀ i,0 ≤ R i) ∧ ∀ ε : ℝ,0 < ε → ∃ E : Transmission X,
    1/(E.size:ℝ) ≤ ε ∧ (∀ i,|E.rate i-R i| ≤ ε) ∧
    ∃ read : (E.T → Y) → Net.Payload E.bits,
      ∀ w,G w → error (Ch.table w) E.send read ≤ ε

omit [∀ i,Fintype (X i)] in
theorem unknown_converse {G : Table X Y → Prop} {R : ι → ℝ} (h : Unknown G R) :
    Operational (tables G) R := by
  refine ⟨h.1,fun ε he ↦ ?_⟩
  obtain ⟨E,hl,hr,f,hf⟩ := h.2 ε he
  refine ⟨E,hl,hr,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨f,hf w hw⟩

theorem unknown [Nonempty Y] {G : Table X Y → Prop} {R : ι → ℝ}
    (h : Universal (tables G) R) : Unknown G R := by
  obtain ⟨hn,d,hd⟩ := h
  refine ⟨hn,fun ε he ↦ ?_⟩
  obtain ⟨D,hD⟩ := hd Y 0 0 ε he
  refine ⟨D.trained Y,?_,hD.rates,D.learn Y,fun w hw ↦ ?_⟩
  · have hh := D.A.uses_pos D.s
    exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr hh)
      (Nat.cast_le.mpr (D.longer Y))).trans hD.supplied.step
  simpa only [pow_zero,one_mul] using hD.reliable w ⟨w,hw,rfl⟩

theorem compound_region [Nonempty ι] [Nonempty Y] (G : Table X Y → Prop) (R : ι → ℝ) :
    (Unknown G R ↔ Shannon (tables G) R) ∧
    (Universal (tables G) R ↔ Unknown G R) :=
  ⟨⟨fun h ↦ converse (unknown_converse h),fun h ↦ unknown (universal h)⟩,
    ⟨unknown,fun h ↦ universal (converse (unknown_converse h))⟩⟩

namespace Family
variable (A : Family X) (R : ι → ℝ)

def risk (s q : ℕ) (gen : ∀ K,(A.net s).Matrices K (A.bits R s)) :=
  (A.net s).roll.E fun z ↦ flag (((A.net s).draw gen z).poor
    (A.rounds s) (1/(A.uses s:ℝ)^q))

omit [∀ i,Fintype (X i)] in
theorem typical (p q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop,∀ gen,(A.uses s:ℝ)^p*A.risk R s q gen ≤ ε := by
  filter_upwards [(A.rapid (p+q)).eventually_le_const hε] with s hs
  intro gen
  have he : 1/(A.uses s:ℝ)^q*A.risk R s q gen ≤ A.plan.error s :=
    (A.net s).ensemble gen A.step s le_rfl _
  have hn := A.uses_pos s
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (A.uses s)) (p+q))).trans hs)
  rw [pow_add]
  exact le_of_eq (by field_simp)

end Family
end MAC
end
end Capacity


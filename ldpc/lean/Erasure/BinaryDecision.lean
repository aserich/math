module
public import Erasure.BinaryCode

@[expose] public section
namespace OnePool.Erasure.Binary
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I]

/-- Mask and unerased coordinates (zero-filled on the erased set). -/
abbrev Rule (I : Type) := (I → Bool) → (I → Bool) → (I → Bool)

namespace Code
variable (C : Code I) (s : I → Bool) (i : I)

theorem words_pos : 0 < (C.words.card : ℝ) :=
  by exact_mod_cast card_pos.mpr (show C.words.Nonempty from ⟨_,C.zero⟩)

/-- With a uniform prior and known erasure mask, the probability of the
actual word given the output is the inverse of the size of its fibre. -/
def uncertainty :=
  (∑ u ∈ C.words, -log ((C.compatible s (view s u)).card : ℝ)⁻¹ / log 2) /
    C.words.card

theorem uniform_bits : C.uncertainty s = C.bits s := by
  unfold uncertainty
  have he (u) (hu : u ∈ C.words) :
      -log ((C.compatible s (view s u)).card : ℝ)⁻¹ / log 2 = C.bits s := by
    rw [log_inv,neg_neg,C.fibre s hu,bits]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ C.words_pos.ne']

def errorAt (D : Rule I) (u : I → Bool) : ℝ :=
  if D s (view s u) i = u i then 0 else 1

def mistakes (D : Rule I) : ℝ :=
  ∑ j : I, (∑ u ∈ C.words, errorAt s j D u) / C.words.card

def freeCount : ℝ := ∑ j : I, if C.free s j then (1:ℝ) else 0

def decode : Rule I := fun r o =>
  if h : (C.compatible r o).Nonempty then h.choose else fun _ => false

theorem half (D : Rule I) (h : C.free s i) :
    (∑ u ∈ C.words, errorAt s i D u) / C.words.card = 1/2 := by
  obtain ⟨z,hz,hj⟩ := h
  have hx := (mem_filter.mp hz).1
  have hr : (∑ u ∈ C.words, errorAt s i D u) =
      ∑ u ∈ C.words, errorAt s i D (flip z u) := by
    exact (sum_bij' (fun u _ => flip z u) (fun u _ => flip z u)
      (fun _ hu => C.plus hu hx) (fun _ hu => C.plus hu hx)
      (fun u _ => flip_invol z u) (fun u _ => flip_invol z u)
      (fun _ _ => rfl)).symm
  have he (u : I → Bool) (_ : u ∈ C.words) :
      errorAt s i D u + errorAt s i D (flip z u) = (1:ℝ) := by
    rw [errorAt,errorAt,C.shift_view s hz]
    simp only [flip,hj]
    cases u i <;> cases D s (view s u) i <;> norm_num
  have hh := sum_congr (s₂:=C.words) rfl he
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← hr] at hh
  exact (div_eq_iff C.words_pos.ne').mpr (by linarith)

theorem lower (D : Rule I) : C.freeCount s / 2 ≤ C.mistakes s D := by
  rw [freeCount,mistakes,sum_div]
  refine sum_le_sum fun j _ => ?_
  split
  · next h => exact (C.half s j D h).ge
  rw [zero_div]
  exact div_nonneg (sum_nonneg fun _ _ => by unfold errorAt; split <;> norm_num) C.words_pos.le

theorem optimal : C.mistakes s C.decode = C.freeCount s / 2 := by
  rw [freeCount,mistakes,sum_div]
  refine sum_congr rfl fun j _ => ?_
  split
  · next h => exact C.half s j _ h
  next h =>
    suffices ∀ u ∈ C.words, errorAt s j C.decode u = 0 by rw [sum_eq_zero this,zero_div,zero_div]
    intro u hu
    have hc : (C.compatible s (view s u)).Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
    have hv : C.decode s (view s u) ∈ C.compatible s (view s u) := by
      rw [decode,dite_eq_left hc]
      exact hc.choose_spec
    have hw := C.diff_hidden s (mem_filter.mp hv).1 hu (mem_filter.mp hv).2
    rw [errorAt,ite_eq_left]
    by_contra hn
    apply h
    exact ⟨_,hw,by
      unfold flip
      exact (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ hn⟩

variable [DecidableEq I]

def leverage (s : I → Bool) := ∑ i, C.pivotal i s

theorem mean_free {ε : ℝ} (h : ε ∈ Probability) :
    let p := joint fun _ : I => coin h
    p.E C.freeCount = ε * p.E C.leverage := by
  intro p
  unfold freeCount leverage
  rw [p.sum univ (fun s i => if C.free s i then (1:ℝ) else 0),
    p.sum univ (fun s i => C.pivotal i s), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [C.pivotal_free]
  apply mask_one _ _ _ _ rfl
  intro r b
  simp [pivotal]
end Code
end
end OnePool.Erasure.Binary

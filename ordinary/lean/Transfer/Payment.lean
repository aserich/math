module

public import Transfer.Allocate

@[expose] public section

namespace Transfer
open Finset
noncomputable section
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}

theorem mass_reduction {u : P → ℝ} {T : Finset I} (upper : ∀ p, u p ≤ w p)
    (loc : ∀ p, u p < w p → ends p ⊆ T) :
    mass ends w T - mass ends u T = ∑ p, (w p-u p) := by
  unfold mass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : ends p ⊆ T
  · simp [h]
  · have he : u p = w p := le_antisymm (upper p) (not_lt.mp fun hl => h (loc p hl))
    simp [h,he]

/-- The weight charged at i is restricted to its incident items within
one tight set. All residual inequalities there exclude i's capacity. -/
structure Payment (ends : P → Finset I) (w : P → ℝ) (c : I → ℝ) (K : ℕ) (i : I) where
  set : Finset I
  mem : i ∈ set
  size : set.card ≤ K
  pay : P → ℝ
  nn : ∀ p, 0 ≤ pay p
  bounded : ∀ p, pay p ≤ w p
  site : ∀ p, 0 < pay p → i ∈ ends p ∧ ends p ⊆ set
  fit : Fits ends (away c i) set (fun p => w p-pay p)
  tight : mass ends (fun p => w p-pay p) set = ∑ j ∈ set, away c i j
  dominates : ∀ U : Finset I, i ∈ U → U.card ≤ K →
    mass ends w U - (∑ j ∈ U, c j) + c i ≤ ∑ p, pay p

theorem payments [Fintype I] (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c M) (hk : 1 ≤ K) (hM : K ≤ M) (i : I) :
    Nonempty (Payment ends w c K i) := by
  obtain ⟨R⟩ := regions ends w c hk i
  obtain ⟨u,hu⟩ := R.prepare hw hb hM univ
  obtain ⟨S,hs,hsi,he,ha⟩ := hu.sat
  refine ⟨⟨S,hsi,(card_le_card hs).trans R.size,fun p => w p-u p,
    fun p => sub_nonneg.mpr (hu.upper p),fun p => sub_le_self _ (hu.nonneg p),?_,?_,?_,?_⟩⟩
  · intro p h
    exact ⟨(hu.localize p (sub_pos.mp h)).1,ha p (mem_univ p) (sub_pos.mp h)⟩
  · simpa only [sub_sub_cancel] using
      (show Fits ends (away c i) S u from fun T hT => hu.fits T (hT.trans hs))
  · simpa only [sub_sub_cancel] using he
  · intro U hi hU
    have hd := hu.fits R.set le_rfl
    rw [away_sum' c R.mem] at hd
    rw [← mass_reduction (ends := ends) (T := R.set) hu.upper
      (fun p h => (hu.localize p h).2)]
    linarith only [R.best U hi hU,hd]

end
end Transfer


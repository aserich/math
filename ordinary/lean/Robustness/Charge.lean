module
public import Robustness.Parallel

@[expose] public section
namespace Transfer.Short
open Finset
noncomputable section

/-! Restore at the cardinality of a maximizer of the normalized local deficit.
The existing unnormalized payment at that radius can only improve its ratio. -/
variable {I P : Type*} [DecidableEq I] [Fintype P]
    {ends : P → Finset I} {w : P → ℝ} {c : I → ℝ} {K M : ℕ} {i : I}

def gap (ends : P → Finset I) (w : P → ℝ) (c : I → ℝ) (U : Finset I) :=
  mass ends w U - ∑ j ∈ U, c j

def den (T : Finset I) := max ((T.card:ℝ)-1) 1

omit [DecidableEq I] in
theorem den_pos (U : Finset I) : 0 < den U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)

omit [DecidableEq I] in
theorem den_size {U : Finset I} (hu : 2 ≤ U.card) : den U = (U.card:ℝ)-1 :=
  max_eq_left (by linarith only [show (2:ℝ) ≤ U.card by exact_mod_cast hu])

omit [DecidableEq I] in
theorem den_mono {S T : Finset I} (h : S.card ≤ T.card) : den S ≤ den T :=
  max_le_max (sub_le_sub (by exact_mod_cast h : (S.card:ℝ) ≤ T.card) le_rfl) le_rfl

structure Charge (ends : P → Finset I) (w : P → ℝ) (c : I → ℝ) (K : ℕ) (i : I) where
  level : ℕ
  cap : level ≤ K
  plan : Payment ends w c level i
  best : ∀ U : Finset I, i ∈ U → U.card ≤ K →
    (gap ends w c U + c i) / den U ≤ (∑ p, plan.pay p) / den plan.set

theorem charges [Fintype I] (hw : ∀ p, 0 ≤ w p)
    (hb : Budget ends w c M) (hk : 1 ≤ K) (hM : K ≤ M) (i : I) :
    Nonempty (Charge ends w c K i) := by
  let T := univ.filter (fun U : Finset I => i ∈ U ∧ U.card ≤ K)
  have he : T.Nonempty := ⟨{i},by simp [T,hk]⟩
  let f := fun U => (gap ends w c U + c i) / den U
  obtain ⟨S,hS,hs⟩ := T.exists_max_image f he
  obtain ⟨hi,hk'⟩ := (mem_filter.mp hS).2
  obtain ⟨P⟩ := payments hw hb (card_pos.mpr ⟨i,hi⟩) (hk'.trans hM) i
  refine ⟨⟨S.card,hk',P,?_⟩⟩
  intro U hu hU
  refine (hs U (mem_filter.mpr ⟨mem_univ _,hu,hU⟩)).trans ?_
  apply le_trans (div_le_div_of_nonneg_right (P.dominates S hi le_rfl) (den_pos _).le)
  exact div_le_div_of_nonneg_left (sum_nonneg fun p _ => P.nn p) (den_pos _) (den_mono P.size)

namespace Charge
variable (s : Charge ends w c K i)

def full := ∑ p, s.plan.pay p
def rate := s.full / den s.plan.set
def paid (p : P) := s.plan.pay p / den s.plan.set

theorem full_nn : 0 ≤ s.full := sum_nonneg fun p _ => s.plan.nn p

theorem full_eq : s.full = gap ends w c s.plan.set + c i := by
  have hh := mass_reduction (ends:=ends) (T:=s.plan.set)
    (u:=fun p => w p-s.plan.pay p)
    (fun p => sub_le_self _ (s.plan.nn p))
    (fun p h => (s.plan.site p (by linarith)).2)
  rw [s.plan.tight,away_sum' c s.plan.mem] at hh
  simp only [sub_sub_cancel] at hh
  unfold full gap
  linarith only [hh]

theorem full_le (hb : Budget ends w c M) (hM : K ≤ M) : s.full ≤ c i := by
  rw [s.full_eq,gap]
  exact add_le_of_nonpos_left (sub_nonpos.mpr
    (hb _ (s.plan.size.trans (s.cap.trans hM))))

theorem rate_sum : ∑ p, s.paid p = s.rate := by
  simp only [paid,rate,full,div_eq_mul_inv,Finset.sum_mul]

theorem paid_nn (p : P) : 0 ≤ s.paid p := div_nonneg (s.plan.nn p) (den_pos _).le

theorem paid_le (p : P) : s.paid p ≤ s.plan.pay p :=
  div_le_self (s.plan.nn p) (le_max_right _ _)

theorem bound {U : Finset I} (hi : i ∈ U) (hu : 2 ≤ U.card) (hU : U.card ≤ K) :
    gap ends w c U + c i ≤ s.rate*((U.card:ℝ)-1) := by
  rw [← den_size hu]
  exact (div_le_iff₀ (den_pos U)).mp (s.best U hi hU)

end Charge

end
end Transfer.Short

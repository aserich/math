module
public import Sockets.Budget

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

variable [DecidableEq Y]

def full (Q : Type) (k n : ℕ) : Sheet Q k n := fun _ => .live

theorem legal_full (hb : 1 ≤ b) : Legal (full Q k n) b := fun _ => Row.legal_live hb

theorem Ready.complete (l : Ready M tag b) (I : Finset (Fin n)) (e : Design n tag) :
    network M (full Q k n) e =
      network M (cold Q k I) e ⋆ₛ stack (atRow M (cold Q k Iᶜ) e) := by
  have he (r) : atRow M (full Q k n) e r =
      atRow M (cold Q k I) e r ⋆ₛ atRow M (cold Q k Iᶜ) e r := by
    by_cases h : r ∈ I
    · simp [atRow,cold,full,h,rowChannel,together_skip]
    simp [atRow,cold,full,h,rowChannel,skip_together]
  rw [network,network,funext he,Bundle.merge (l.row (legal_cold I l.ge) e)
    (l.row (legal_cold Iᶜ l.ge) e),together_assoc]

theorem Ready.cold_le (l : Ready M tag b) (I : Finset (Fin n)) :
    totalGain M tag (cold Q k I) ≤ totalGain M tag (full Q k n) := by
  refine (wireLaw n tag).mono fun e => ?_
  rw [l.complete I]
  exact (l.net (legal_cold I l.ge) e).adds (stack_block l.top
    (l.row (legal_cold Iᶜ l.ge) e)).toChan _

theorem Ready.cold_point (l : Ready M tag b) (I : Finset (Fin n)) (e : Design n tag) :
    gain (network M (full Q k n) e) (iid M.prior n) ≤
      gain (network M (cold Q k I) e) (iid M.prior n) + (Iᶜ.card:ℝ)*(2*roof k b) := by
  have hv := l.row (legal_cold Iᶜ l.ge) e
  have hh (r) : Change (atRow M (cold Q k Iᶜ) e r) skipObs (if r ∈ Iᶜ then 2*roof k b else 0) := by
    split
    · exact Change.erase (hv r)
    next hr =>
      rw [atRow_empty _ _ (show r ∈ free (cold Q k Iᶜ) by rw [free_cold];exact mem_compl.mpr hr)]
      exact Change.refl _
  have hx := (change_stack l.top hv (E := vacant _ n) (fun _ => blank l.top) hh).pre
    (l.net (legal_cold I l.ge) e)
  rw [stack_blank,together_skip,← l.complete I,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul] at hx
  exact sub_le_iff_le_add'.mp (abs_le.mp (hx.gain (l.net (legal_full l.ge) e)
    (l.net (legal_cold I l.ge) e) _)).2

theorem Ready.full_le (l : Ready M tag b) (I : Finset (Fin n)) :
    totalGain M tag (full Q k n) ≤
      totalGain M tag (cold Q k I) + (Iᶜ.card:ℝ)*(2*roof k b) :=
  ((wireLaw n tag).mono (l.cold_point I)).trans_eq (by rw [Dist.add,Dist.const];rfl)

omit [DecidableEq Y] in
theorem schedule_cold [NeZero n] (Q : Type) (k : ℕ) (I : Finset (Fin n)) :
    schedule (cold Q k I) = stage Q k (I.card/(n:ℝ)) := by
  have ht : (schedule (cold Q k I)).time = I.card/(n:ℝ) := by simp [schedule]
  suffices hh : (schedule (cold Q k I)).extra = (stage Q k (I.card/(n:ℝ))).extra by
    exact congrArg₂ Exposure.mk ht hh
  funext i f
  rw [schedule_apply]
  have he (r) : (cold Q k I r).extra i f =
      skipObs f - if r ∈ I then skipObs f else 0 := by
    by_cases h : r ∈ I <;> simp [h,cold,Row.extra,Row.test,vacant]
  simp only [he,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,stage,Pi.smul_apply,smul_eq_mul]
  have hn := (cast_pos n).ne'
  field_simp

end
end Sockets


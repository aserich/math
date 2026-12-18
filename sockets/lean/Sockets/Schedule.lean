module
public import Sockets.Bridge

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}

variable {A A' : Sheet Q k n} {R : Row Q k}

def schedule (A : Sheet Q k n) : Exposure Q k :=
  ⟨(liveSet A).card/(n:ℝ),(n:ℝ)⁻¹ • ∑ r, (A r).extra⟩

theorem schedule_apply (A : Sheet Q k n) (i : Fin k) (f : (Q → ℝ) → ℝ) :
    (schedule A).extra i f = (∑ r, (A r).extra i f) / (n:ℝ) := by
  simp only [schedule,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,div_eq_inv_mul]

theorem live_le (A : Sheet Q k n) : (liveSet A).card ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem free_le (A : Sheet Q k n) : (free A).card ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem live_add (_hr : r ∈ free A) :
    liveSet (Function.update A r .live) = insert r (liveSet A) := by
  ext i
  by_cases e : i = r
  · simp [e]
  simp [e]

theorem idle_not_live (hr : r ∈ free A) : r ∉ liveSet A := by
  simp [mem_free.mp hr]

theorem live_after (hr : r ∈ free A) :
    (liveSet (Function.update A r .live)).card = (liveSet A).card + 1 := by
  rw [live_add hr,card_insert_of_notMem (idle_not_live hr)]

theorem live_test (hr : r ∈ free A) (D : Fin k → Rate Q) :
    liveSet (Function.update A r (.tests D)) = liveSet A := by
  ext i
  by_cases e : i = r
  · simp [e,mem_free.mp hr]
  simp [e]

theorem extra_total (A : Sheet Q k n) (i : Fin k) :
    (schedule A).extra i = (n:ℝ)⁻¹ • ∑ r, (A r).extra i := by
  simp only [schedule,Pi.smul_apply,Finset.sum_apply]

theorem extra_replace (A : Sheet Q k n) (r : Fin n) (R : Row Q k) :
    (schedule (Function.update A r R)).extra + (n:ℝ)⁻¹ • (A r).extra =
      (schedule A).extra + (n:ℝ)⁻¹ • R.extra := by
  have he : (fun i => (Function.update A r R i).extra) =
      Function.update (fun i => (A i).extra) r R.extra := by
    funext j
    by_cases h : j=r <;> simp [h]
  change ((n:ℝ)⁻¹ • ∑ i, (Function.update A r R i).extra) + _ =
    ((n:ℝ)⁻¹ • ∑ i, (A i).extra) + _
  rw [he,sum_update_of_mem (mem_univ r),← smul_add,← smul_add]
  have hx := sum_update_of_mem (mem_univ r) (fun i => (A i).extra) (A r).extra
  rw [Function.update_eq_self] at hx
  rw [hx]
  abel_nf

theorem extra_live (hr : r ∈ free A) :
    (schedule A).extra = (schedule (Function.update A r .live)).extra + (n:ℝ)⁻¹ • vacant Q k := by
  have he := extra_replace A r .live
  rw [mem_free.mp hr,show (Row.live : Row Q k).extra = 0 from rfl,smul_zero,add_zero] at he
  exact he.symm

theorem extra_test (hr : r ∈ free A) (D : Fin k → Rate Q) :
    (schedule (Function.update A r (.tests D))).extra + (n:ℝ)⁻¹ • vacant Q k =
      (schedule A).extra + (n:ℝ)⁻¹ • D := by
  have he := extra_replace A r (.tests D)
  rw [mem_free.mp hr] at he
  exact he

theorem time_live (hr : r ∈ free A) :
    (schedule A).time + (n:ℝ)⁻¹ = (schedule (Function.update A r .live)).time := by
  simp only [schedule,live_after hr,Nat.cast_succ,div_eq_mul_inv]
  ring

theorem time_test (hr : r ∈ free A) (D : Fin k → Rate Q) :
    (schedule (Function.update A r (.tests D))).time = (schedule A).time := by
  simp only [schedule,live_test hr]

variable [NeZero n]

theorem schedule_eval {f : (Q → ℝ) → ℝ} (A : Sheet Q k n) (i : Fin k)
    (h : ∀ r, (A r).test i f = 1) :
    (schedule A).extra i f = 1 - (schedule A).time := by
  have he (r) : (A r).extra i f = 1 - if (A r).active then 1 else 0 := by
    by_cases hr : A r = .live
    · simp [hr,Row.extra]
    simp [(A r).inactive hr,h,hr]
  rw [schedule_apply]
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sum_boole,sub_div,div_self (cast_pos n).ne']
  rfl

theorem schedule_time (A : Sheet Q k n) : (schedule A).time ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (cast_pos n)).mpr (Nat.cast_le.mpr (live_le A))⟩

theorem Legal.allowed (v : Legal A b) (hb : 1 ≤ b) : Allowed (schedule A) b := by
  refine ⟨schedule_time A,fun i => ?_,fun i => schedule_eval A i (f := fun _ => 1)
    (fun r => (v r i).unit),fun i x => schedule_eval A i (f := fun u => u x) (fun r => (v r i).coord x)⟩
  rw [extra_total]
  refine (valid_sum _ hb fun r _ => ?_).scale (by positivity)
  by_cases e : A r = .live
  · rw [e]
    exact Valid.zero hb
  rw [(A r).inactive e]
  exact (v r i).toValid

end
end Sockets


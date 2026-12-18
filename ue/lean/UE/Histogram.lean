module
public import UE.Comparison

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}
variable {A : Type} [Fintype A] {L : UE.Dist A} {U : A → UE.Dist V}
  {D' R' : UE.Dist (Row V k)}
variable [DecidableEq A] {z : V → A}

def group (z : V → A) (a : A) (S : Finset V) := S.filter (fun v => z v = a)

def hist (z : V → A) (a : A) := (group z a univ).card

omit [DecidableEq V] [Fintype A] in
theorem hist_cast (z : V → A) (a) : (hist z a:ℝ) = ∑ v, mask (z v = a) := by
  simp only [hist,group,mask_def,sum_boole]

omit [DecidableEq V] [Fintype A] in
theorem hist_le (z : V → A) (a) : hist z a ≤ Fintype.card V :=
  card_le_univ _

omit [DecidableEq V] in
theorem hist_counts (z : V → A) : Counts z (hist z) := by
  intro f
  simp_rw [hist_cast,Finset.sum_mul]
  rw [sum_comm]
  simp [mask_def,ite_mul]

omit [DecidableEq V] in
theorem hist_total (z : V → A) : total (hist z) = Fintype.card V := by
  simpa [total,hist,group] using (card_eq_sum_card_fiberwise
    (f := z) (s := univ) (t := univ) (fun _ _ => mem_univ _)).symm

omit [Fintype A] in
theorem hist_zero (x : Config A 0) (a) : hist x a = 0 := by simp [hist,group]

omit [Fintype A] in
theorem hist_cons (x : Config A m) (u a) :
    hist (Fin.cons u x : Config A (m+1)) a = hist x a + if u = a then 1 else 0 := by
  suffices (hist (Fin.cons u x : Config A (m+1)) a:ℝ) =
      (hist x a:ℝ) + ((if u = a then 1 else 0:ℕ):ℝ) from by exact_mod_cast this
  simp only [hist_cast,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mask_def]
  split <;> simp [add_comm]

theorem hist_mean (L : UE.Dist A) (a : A) (m : ℕ) :
    (iid L m).E (fun x => (hist x a:ℝ)) = m*L a := by
  induction m with
  | zero => simp [hist_zero]
  | succ m ih =>
    have he : L.E (fun u => ((if u = a then 1 else 0:ℕ):ℝ)) = L a := by
      simp [Dist.E,mul_ite]
    simp only [iid_succ,hist_cons,Nat.cast_add,Dist.add,Dist.const,he,ih,Nat.cast_succ]
    ring

omit [Fintype A] in
theorem hist_change (x : Config A m) (i : Fin m) (u a) :
    |(hist x a:ℝ) - hist (Function.update x i u) a| ≤ 1 := by
  simp only [hist_cast,← sum_sub_distrib]
  rw [Fintype.sum_eq_single i, Function.update_self]
  · exact abs_sub_le_iff.mpr ⟨by linarith only [mask_nn (u=a),mask_le (x i=a)],
      by linarith only [mask_le (u=a),mask_nn (x i=a)]⟩
  intro j hj
  rw [Function.update_of_ne hj,sub_self]

theorem hist_error (L : UE.Dist A) (a : A) (m : ℕ) :
    (iid L m).E (fun x => |(hist x a:ℝ) - m*L a|) ≤ √(m:ℝ) := by
  simpa only [one_pow,mul_one,hist_mean] using iid_l1 L (m := m)
    (f := fun x => (hist x a:ℝ)) (fun x i u => hist_change x i u a)

end
end UE


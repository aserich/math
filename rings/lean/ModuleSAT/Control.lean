module
public import ModuleSAT.TestBound

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

def scaleTV := 2 / log 2
theorem scaleTV_pos : 0 < scaleTV := div_pos (by norm_num) log_two

theorem Below.near (h : Below μ ν) (ha : ν.E hsize - μ.E hsize ≤ a) :
    Near μ ν (scaleTV * a) := by
  have hn := (sub_nonneg.mpr h.size).trans ha
  refine ⟨mul_nonneg scaleTV_pos.le hn,?_⟩
  intro b hb f hf
  have hh (S T : AddSubgroup G) (he : S < T) :
      2 * b ≤ b * scaleTV * (hsize T - hsize S) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsize_gap he)
      (mul_nonneg hb scaleTV_pos.le))
    rw [scaleTV]
    have hl := log_two
    apply le_of_eq
    field_simp
  have h1 := h (fun S => b * scaleTV * hsize S + f S) (by
    intro S T he
    rcases he.eq_or_lt with rfl|he
    · exact le_rfl
    linarith [(abs_le.mp (hf S)).2,(abs_le.mp (hf T)).1,hh S T he])
  have h2 := h (fun S => b * scaleTV * hsize S - f S) (by
    intro S T he
    rcases he.eq_or_lt with rfl|he
    · exact le_rfl
    linarith [(abs_le.mp (hf S)).1,(abs_le.mp (hf T)).2,hh S T he])
  simp only [Dist.add,Dist.sub,Dist.left] at h1 h2
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha (mul_nonneg hb scaleTV_pos.le)]

def react (w : Marks G F k) (μ : Law G) := charge (inbox w μ) (bill μ)
def hazards (w : Marks G F k) (S : AddSubgroup G) (μ : Law G) :=
  charge (inbox w μ) (hit S)

def exposure (a : Mark G F k) (U : Fin k → AddSubgroup G) :=
  ∑ i, (hsize (reach a U) - hsize (omitAt a U i))

def failures (a : Mark G F k) (S : AddSubgroup G) (U : Fin k → AddSubgroup G) :=
  ∑ i, hit S (msg a U i)

omit [Finite G] in
theorem exposure_bound (a : Mark G F k) (U : Fin k → AddSubgroup G) :
    |exposure a U| ≤ k * log (Nat.card F) := by
  have he (i : Fin k) : |hsize (reach a U) - hsize (omitAt a U i)| ≤ log (Nat.card F) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hsize_mono (omit_le a U i)))]
    exact (sub_le_self _ (hsize_nonneg _)).trans ((hsize_mono le_top).trans_eq hsize_top)
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum (s := univ) (fun i _ => he i))

omit [Finite G] [Finite F] in
theorem failure_bounds (a : Mark G F k) (S : AddSubgroup G) (U : Fin k → AddSubgroup G) :
    failures a S U ∈ Set.Icc (0:ℝ) (k:ℝ) := by
  refine ⟨sum_nonneg fun _ _ => mask_nn _,?_⟩
  exact (sum_le_sum (s := univ) (fun i _ => mask_le (¬S ≤ msg a U i))).trans_eq (by simp)

theorem hazards_bounds (w : Marks G F k) (S : AddSubgroup G) (μ : Law G) :
    hazards w S μ ∈ Set.Icc (0:ℝ) (k:ℝ) := by
  rw [hazards,inbox_charge]
  exact w.bounds fun a => Dist.bounds _ (failure_bounds a S)

theorem gain_tame (w : Marks G F k) : Tame (gain w) (log (Nat.card F) * (k+1:ℝ)) :=
  Tame.rows w (f := fun a U => hsize (reach a U)) (group_nn F) fun _ _ =>
    (abs_of_nonneg (hsize_nonneg _)).le.trans ((hsize_mono le_top).trans_eq hsize_top)

theorem react_tame (w : Marks G F k) :
    Tame (react w) (k * log (Nat.card F) * (k+1:ℝ)) := by
  have he : react w = fun μ => w.E fun a => (iid μ k).E (exposure a) :=
    funext (inbox_bill w)
  rw [he]
  exact Tame.rows w (mul_nonneg (Nat.cast_nonneg _) (group_nn _)) exposure_bound

theorem hazards_tame (w : Marks G F k) (S : AddSubgroup G) :
    Tame (hazards w S) (k * (k+1:ℝ)) := by
  have he : hazards w S = fun μ => w.E fun a => (iid μ k).E (failures a S) :=
    funext fun μ => inbox_charge w μ _
  rw [he]
  apply Tame.rows w (Nat.cast_nonneg _)
  exact fun a U => (abs_of_nonneg (failure_bounds a S U).1).le.trans (failure_bounds a S U).2

variable [NeZero n]

def seen (K : Kernel G (n+1)) := empirical (down K)

omit [Finite F] in
theorem near_next (K : Kernel G (n+1)) (r : Row G F k n) (z : Config Bool k) :
    Near (seen (nextK K r z)) (seen K) (scaleTV * debt K r.2) := by
  apply (empirical_order (down_mono (inf_le_left (a := K) (b := (lin (route r z)).ker)))).near
  rw [← fee_bot,← fee_bot]
  exact (sub_le_sub le_rfl (fee_mono _ (next_bound K r z))).trans
    (le_add_of_nonneg_right (mask_nn _))

theorem seen_close (K : Kernel G (n+1)) :
    Near (empirical K) (seen K) (2/(n+1:ℝ)) := by
  refine ⟨by positivity,?_⟩
  intro b hb f hf
  simp only [seen,empirical,Dist.image_E,uni_E,Nat.cast_succ,down_proj,Fin.sum_univ_succ]
  let g (i : Fin n) := f (proj K i.succ)
  have he : |(∑ i, g i)/n| ≤ b := by rw [← uni_E];exact Dist.abs_bound _ (fun _ => hf _)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  change |(f (proj K 0) + ∑ i, g i)/(n+1:ℝ) - (∑ i, g i)/n| ≤ _
  rw [show (f (proj K 0) + ∑ i, g i)/(n+1:ℝ) - (∑ i, g i)/n =
    (f (proj K 0) - (∑ i, g i)/n)/(n+1:ℝ) from by field_simp;ring,
    abs_div,abs_of_pos (show (0:ℝ) < n+1 by positivity),← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add (hf _) he).trans_eq (by ring))) (by positivity)

end
end ModuleSAT


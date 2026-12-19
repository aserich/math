module
public import ModuleSAT.Flat

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {Z Z' : Batch G F k n m} {M' N' D' : ℕ → ℕ} {H J : AddSubgroup F}

omit [Finite G] [Finite F] in
theorem test_update (Z : Batch G F k n m) (e : Fin m) (r : Row G F k n)
    (L : Kernel G n) (he : H ≤ (skip Z e ⊓ L).map (lin r)) :
    Good (mat (Function.update Z e r)).range H e := by
  apply (delete_test _ _ _).mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp (he hy)
  refine ⟨x,?_,fun i hi => ?_⟩
  · rw [mat_apply,Function.update_self]
  rw [mat_apply,Function.update_of_ne hi]
  exact mem_skip.mp hx.1 i hi

variable [NeZero n]

def predicted (w : Marks G F k) (H : AddSubgroup F)
    (z : Batch G F k n m × Kernel G n) :=
  miss w H (empirical (homogeneous z.1 ⊓ z.2))

/-- The deletion estimate needs only a one-sided comparison. If the final
    empirical product rarely fails then the pre-insertion one also rarely fails. -/
theorem insert_test (w : Marks G F k) (H : AddSubgroup F) (Z : Batch G F k n m)
    (L : Kernel G n) (e : Fin m) (hd : 0 ≤ δ) :
    (rowLaw w n).E (fun r => mask (predicted w H (Function.update Z e r,L) ≤ δ ∧
      ¬ Good (mat (Function.update Z e r)).range H e)) ≤
      δ + (rowLaw w n).E (fun r => debt (widen (skip Z e ⊓ L)) r.2) := by
  let K := skip Z e ⊓ L
  by_cases hh : miss w H (empirical K) ≤ δ
  · refine le_trans ?_ (add_le_add hh le_rfl)
    rw [miss_rows,← Dist.add]
    apply Dist.mono
    intro r
    by_cases hp : Perfect (widen K) r.2
    · refine le_add_of_le_of_nonneg (mask_mono ?_) (debt_nn _ _)
      intro he hu
      apply he.2
      apply test_update _ _ _ L
      rwa [hp.ordinary r.1]
    exact (mask_le _).trans (le_add_of_nonneg_of_le (mask_nn _) (bad_projection _ _ hp))
  have hz (r : Row G F k n) : ¬predicted w H (Function.update Z e r,L) ≤ δ := by
    intro he
    apply hh
    simp only [predicted,hom_update] at he
    exact (miss_anti w H (inf_le_inf_right L inf_le_left)).trans he
  refine le_trans (b := 0) ?_ (add_nonneg hd (Dist.nonneg _ fun _ => debt_nn _ _))
  simp [mask,hz]

theorem delete_test_mean (w : Marks G F k) (H : AddSubgroup F) (d : ℕ)
    (e : Fin m) (hd : 0 ≤ δ) :
    chance (paired w n m d) (fun z => predicted w H z ≤ δ ∧
      ¬ Good (mat z.1).range H e) ≤ δ + budget G k d := by
  rw [chance,paired,Dist.prod_E,draws,iid_refresh _ e]
  refine le_trans (Dist.mono _ ?_) (Dist.const _ _).le
  intro Z
  rw [Dist.swap]
  have hb := row_debt (point (skip Z e)) d w
  rw [← hints_smooth,join_E,point_E] at hb
  have he := (hints G n d).mono fun L => insert_test w H Z L e hd
  rw [Dist.add,Dist.const] at he
  exact he.trans (add_le_add le_rfl hb)

theorem deletion (w : Marks G F k) (H : AddSubgroup F) (m d : ℕ) (hd : 0 ≤ δ) :
    (paired w n m d).E (fun z => mask (predicted w H z ≤ δ) *
      (misses (mat z.1).range H).card) ≤ m * (δ + budget G k d) := by
  classical
  have he := sum_le_sum (s := univ) (fun e _ =>
    delete_test_mean (n := n) (m := m) w H d e hd)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  unfold chance at he
  rw [← Dist.sum _ univ (fun z e =>
    mask (predicted w H z ≤ δ ∧ ¬ Good (mat z.1).range H e))] at he
  refine le_trans (Dist.mono _ fun z => ?_) he
  simp only [mask_and,← mul_sum]
  simp only [mask_def,← sum_filter,misses,sum_const,nsmul_eq_mul,mul_one,le_refl]

end
end ModuleSAT


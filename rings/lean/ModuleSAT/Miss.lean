module
public import ModuleSAT.ModOut
public import ModuleSAT.Gate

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

/-- Probability that a product of local projection groups cannot supply H. -/
def miss (w : Marks G F k) (H : AddSubgroup F) (μ : Law G) :=
  w.E fun a => (iid μ k).E (fun U => mask (¬ H ≤ reach a U))

theorem miss_nn (w : Marks G F k) (H : AddSubgroup F) (μ : Law G) : 0 ≤ miss w H μ :=
  w.nonneg fun _ => Dist.nonneg _ fun _ => mask_nn _

theorem miss_ct (w : Marks G F k) (H : AddSubgroup F) : Continuous (miss w H) :=
  Dist.exp_ct continuous_const fun _ => (Dist.E_ct _).comp (iid_ct k)

def gap (H : AddSubgroup F) (Z : Batch G F k n m) (L : Kernel G n) :=
  loss (homogeneous Z ⊓ L) (homogeneous (reduced H Z) ⊓ L) (m * hsize H)

theorem gap_step (H : AddSubgroup F) (Z : Batch G F k n m) (L : Kernel G n)
    (r : Row G F k n) :
    log 2 * mask (¬ H ≤ (homogeneous Z ⊓ L).map (lin r)) ≤
      gap H (Fin.cons r Z) L - gap H Z L := by
  have hi := inf_le_inf_right L (hom_inclusion H Z)
  rw [gap,gap,homogeneous_cons,reduced_cons,inf_right_comm _ _ L,inf_right_comm _ _ L,
    Nat.cast_succ,add_mul,one_mul]
  by_cases hh : H ≤ (homogeneous Z ⊓ L).map (lin r)
  · rw [drop (not_not.mpr hh),mul_zero]
    exact sub_nonneg.mpr (insertion_mono hi _ _ _)
  rw [keep hh,mul_one]
  exact insertion_strict hi _ _ _ hh

variable [NeZero n]

theorem miss_rows (w : Marks G F k) (H : AddSubgroup F) (L : Kernel G n) :
    miss w H (empirical L) =
    (rowLaw w n).E (fun r => mask (¬ H ≤ reach r.1 (proj L ∘ r.2))) :=
  (row_draws w L fun a U => mask (¬ H ≤ reach a U)).symm

theorem miss_anti (w : Marks G F k) (H : AddSubgroup F) (h : L ≤ M) :
    miss w H (empirical M) ≤ miss w H (empirical L) := by
  rw [miss_rows,miss_rows]
  exact Dist.mono _ fun r => mask_mono fun hu hl =>
    hu (hl.trans (reach_mono _ fun _ => proj_mono h _))

theorem miss_step (w : Marks G F k) (H : AddSubgroup F) (Z : Batch G F k n m)
    (L : Kernel G n) :
    log 2 * miss w H (empirical (homogeneous Z ⊓ L)) ≤
      (rowLaw w n).E (fun r => gap H (Fin.cons r Z) L) - gap H Z L := by
  rw [miss_rows,← Dist.left]
  have h := (rowLaw w n).mono (gap_step H Z L)
  rw [Dist.sub,Dist.const] at h
  refine le_trans ?_ h
  exact Dist.mono _ fun r => mul_le_mul_of_nonneg_left
    (mask_mono fun hu hl => hu (hl.trans (lin_le _ _))) (log_nonneg (by norm_num))

def hints (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] (d : ℕ) :=
  sweep d (pins n G)

def paired (w : Marks G F k) (n : ℕ) [NeZero n] (m d : ℕ) :=
  (draws w n m).prod (hints G n d)

theorem hints_smooth (P : Ensemble G n) (d : ℕ) :
    P ⊠ₘ hints G n d = smooth P d := by
  apply Dist.ext_E
  intro f
  simp only [hints,smooth,pinned,sweep,Dist.mix_E,join_E]
  exact Dist.swap _ _ _

theorem paired_yard (w : Marks G F k) (m d : ℕ) (f : Kernel G n → ℝ) :
    (paired w n m d).E (fun z => f (homogeneous z.1 ⊓ z.2)) = (yard w n m d).E f := by
  rw [yard,← hints_smooth,← draws_image,join_E,Dist.image_E,paired,Dist.prod_E]

theorem paired_view (w : Marks G F k) (m d : ℕ) (f : Law G → ℝ) :
    (paired w n m d).E (fun z => f (empirical (homogeneous z.1 ⊓ z.2))) = view w n m d f := by
  rw [view_eq,← paired_yard]

theorem paired_succ (w : Marks G F k) (m d : ℕ)
    (f : Batch G F k n (m+1) × Kernel G n → ℝ) :
    (paired w n (m+1) d).E f = (paired w n m d).E (fun z =>
      (rowLaw w n).E (fun r => f (Fin.cons r z.1,z.2))) := by
  simp only [paired,Dist.prod_E,draws,iid_succ]
  rw [Dist.swap]
  exact Dist.eq _ fun _ => Dist.swap _ _ _

end
end ModuleSAT


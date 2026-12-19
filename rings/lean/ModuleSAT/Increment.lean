module
public import ModuleSAT.Miss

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

def pinnedDeficit (w : Marks G F k) (H : AddSubgroup F) (n : ℕ) [NeZero n] (m d : ℕ) :=
  (paired w n m d).E (fun z => gap H z.1 z.2)

variable [NeZero n]

theorem pinnedDeficit_eq (w : Marks G F k) (H : AddSubgroup F) (m d : ℕ) :
    pinnedDeficit w H n m d =
    m * hsize H + volume w n m d - volume (quotientLaw w H) n m d := by
  have he : (paired w n m d).E (fun z => hsize (homogeneous (reduced H z.1) ⊓ z.2)) =
      (yard (quotientLaw w H) n m d).E hsize := by
    rw [← paired_yard,paired,paired,Dist.prod_E,Dist.prod_E,← quotient_draws,Dist.image_E]
  rw [pinnedDeficit,gap_def,Dist.sub,Dist.add,Dist.const,he,paired_yard,volume_eq,volume_eq]
  where
    gap_def : (fun z : Batch G F k n m × Kernel G n => gap H z.1 z.2) =
        fun z => m * hsize H + hsize (homogeneous z.1 ⊓ z.2) -
          hsize (homogeneous (reduced H z.1) ⊓ z.2) := rfl

theorem pinnedDeficit_zero (w : Marks G F k) (H : AddSubgroup F) (d : ℕ) :
    pinnedDeficit w H n 0 d = 0 := by
  rw [pinnedDeficit_eq,volume_eq,volume_eq]
  simp [yard]

theorem pinnedDeficit_step (w : Marks G F k) (H : AddSubgroup F) (m d : ℕ) :
    log 2 * view w n m d (miss w H) ≤ pinnedDeficit w H n (m+1) d - pinnedDeficit w H n m d := by
  rw [pinnedDeficit,pinnedDeficit,paired_succ,← paired_view,← Dist.left,← Dist.sub]
  exact Dist.mono _ fun _ => miss_step w H _ _

theorem view_miss_step (w : Marks G F k) (H : AddSubgroup F) (m d : ℕ) :
    view w n m d (miss w H) ≤ view w n (m+1) d (miss w H) := by
  rw [view_eq,view_eq,yard_next,join_E]
  exact Dist.mono _ fun L => (Dist.const _ _).symm.trans_le
    (Dist.mono _ fun _ => miss_anti w H inf_le_left)

theorem view_miss_nn (w : Marks G F k) (H : AddSubgroup F) (m d : ℕ) :
    0 ≤ view w n m d (miss w H) := by
  rw [view_eq]
  exact Dist.nonneg _ fun _ => miss_nn _ _ _

theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

/-- A finite difference estimate, valid for deterministic row counts and a
    common pin record. Each failed test costs at least one bit. -/
theorem pinnedDeficit_steps (w : Marks G F k) (H : AddSubgroup F) (d : ℕ) (hl : m ≤ j) :
    (j - (m:ℝ)) * log 2 * view w n m d (miss w H) ≤ pinnedDeficit w H n j d - pinnedDeficit w H n m d := by
  induction j, hl using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hu := monotone_nat_of_le_succ (view_miss_step (n := n) w H · d) hj
    rw [Nat.cast_succ]
    linarith [pinnedDeficit_step (n := n) w H j d,mul_le_mul_of_nonneg_left hu log2_pos.le]

theorem pinnedDeficit_mono (w : Marks G F k) (H : AddSubgroup F) (d : ℕ) (hl : m ≤ j) :
    pinnedDeficit w H n m d ≤ pinnedDeficit w H n j d :=
  sub_nonneg.mp ((mul_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl)) log2_pos.le)
    (view_miss_nn w H m d)).trans (pinnedDeficit_steps w H d hl))

theorem pinnedDeficit_nn (w : Marks G F k) (H : AddSubgroup F) (m d : ℕ) :
    0 ≤ pinnedDeficit w H n m d :=
  (pinnedDeficit_zero w H d).symm.trans_le (pinnedDeficit_mono w H d (Nat.zero_le _))

theorem volume_cost (w : Marks G F k) (m d : ℕ) :
    |volume w n m d - rankMean w n m| ≤ d * log (Nat.card G) := by
  rw [volume_eq,yard,rankMean,abs_of_nonpos (sub_nonpos.mpr (smooth_order _ d).size),neg_sub]
  exact smooth_cost _ _

end
end ModuleSAT


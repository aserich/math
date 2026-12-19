module
public import ModuleSAT.Ceiling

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

variable [NeZero n]
  {f g : Law G → ℝ}

theorem row_debt (P : Ensemble G n) (d : ℕ) (w : Marks G F k) :
    ((smooth P d).E fun L => (rowLaw w n).E (fun r => debt (widen L) r.2)) ≤ budget G k d := by
  have he := debt_row (wide P) d w
  rwa [oldPins_wide,wide_E] at he

theorem bad_projection (K : Kernel G (n+1)) (v : Fin k → Fin n) (h : ¬ Perfect K v) :
    1 ≤ debt K v := by
  rw [debt,keep h]
  exact le_add_of_nonneg_left (drift_nn K v)

theorem row_gap (L : Kernel G n) (r : Row G F k n) :
    |hsize (L.map (lin r)) - hsize (reach r.1 (proj L ∘ r.2))| ≤
      log (Nat.card F) * debt (widen L) r.2 := by
  by_cases h : Perfect (widen L) r.2
  · rw [h.ordinary r.1,sub_self,abs_zero]
    exact mul_nonneg (group_nn F) (debt_nn _ _)
  rw [abs_of_nonpos (sub_nonpos.mpr (hsize_mono (lin_le L r)))]
  have he : hsize (reach r.1 (proj L ∘ r.2)) ≤ log (Nat.card F) :=
    (hsize_mono le_top).trans_eq hsize_top
  linarith [hsize_nonneg (L.map (lin r)),mul_le_mul_of_nonneg_left
    (bad_projection (widen L) r.2 h) (group_nn F)]

theorem yard_next (w : Marks G F k) (m d : ℕ) :
    yard w n (m+1) d = yard w n m d ⊠ₘ rowCut w n := by
  rw [yard,yard,copies_succ,smooth_join]

theorem row_delta (w : Marks G F k) (m d : ℕ) :
    |volume w n m d - volume w n (m+1) d - view w n m d (gain w)| ≤
      log (Nat.card F) * budget G k d := by
  rw [volume_eq,volume_eq,view_eq,yard_next,join_cost,← Dist.sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_debt (copies (rowCut w n) m) d w) (group_nn F))
  rw [← Dist.left]
  apply le_trans (Dist.abs_le _ _)
  apply Dist.mono
  intro L
  rw [row_drop,← row_gain,← Dist.sub,← Dist.left]
  exact (Dist.abs_le _ _).trans (Dist.mono _ (row_gap L))

omit [Finite F] in
theorem near_row (L : Kernel G n) (r : Row G F k n) :
    Near (empirical (L ⊓ (lin r).ker)) (empirical L) (scaleTV * debt (widen L) r.2) := by
  have hh := near_next (widen L) r (blank k)
  simp only [seen,nextK,route_blank,down_cut,down_widen] at hh
  exact hh

theorem row_test (w : Marks G F k) (m d : ℕ) (hf : Tame f a) :
    |view w n (m+1) d f - view w n m d f| ≤ a * scaleTV * budget G k d := by
  rw [view_eq,view_eq,yard_next,join_E,← Dist.sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_debt (copies (rowCut w n) m) d w)
    (mul_nonneg hf.nn scaleTV_pos.le))
  rw [← Dist.left]
  apply le_trans (Dist.abs_le _ _)
  apply Dist.mono
  intro L
  rw [rowCut,Dist.image_E,← Dist.left]
  have he := (rowLaw w n).abs_le (fun r => f (empirical (L ⊓ (lin r).ker)) - f (empirical L))
  rw [Dist.sub,Dist.const] at he
  refine he.trans (Dist.mono _ fun r => ?_)
  rw [mul_assoc]
  exact hf.close (near_row L r)

theorem row_tests (w : Marks G F k) (m d j : ℕ) (hf : Tame f a) :
    |view w n (m+j) d f - view w n m d f| ≤ j * (a * scaleTV * budget G k d) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_*_)]
    exact (abs_sub_le _ _ _).trans (add_le_add (row_test (n := n) w (m+j) d hf) ih)

theorem many_delta (w : Marks G F k) (m d j : ℕ) (hl : j ≤ l) :
    |volume w n m d - volume w n (m+j) d - j * view w n m d (gain w)| ≤
      j * ((log (Nat.card F) + l * (log (Nat.card F)*(k+1:ℝ) * scaleTV)) * budget G k d) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := row_delta (n := n) w (m+j) d
    have hu := row_tests (n := n) w m d j (gain_tame w)
    have hh := ih (by omega)
    have hp := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ l by exact_mod_cast Nat.le_of_succ_le hl)
      (mul_nonneg (mul_nonneg (gain_tame w).nn scaleTV_pos.le) (budget_nn G k d))
    rw [Nat.cast_succ,← Nat.add_assoc m j 1,abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,
      (abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hu).1,(abs_le.mp hu).2]

end
end ModuleSAT


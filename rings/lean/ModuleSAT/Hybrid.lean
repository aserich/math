module
public import ModuleSAT.Attenuate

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

omit [NeZero n] in
theorem satFactor_bounds (w : Marks G F k) (S : AddSubgroup G) (hn : k ≤ n+1)
    (μ : Law G) : satFactor w S n μ ∈ Set.Icc (0:ℝ) 1 := by
  have he := hazards_bounds w S μ
  have hk : (k:ℝ) ≤ n+1 := by exact_mod_cast hn
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (mul_nonneg (qn_pos n).le he.1)⟩
  rw [qn,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact he.2.trans hk

omit [NeZero n] in
theorem sat_power_tame (w : Marks G F k) (S : AddSubgroup G) (hn : k ≤ n+1)
    (ht : m * qn n ≤ t) :
    Tame (fun μ => satFactor w S n μ ^ m) (1 + t * (k * (k+1:ℝ))) := by
  have ht' := (mul_nonneg (Nat.cast_nonneg _) (qn_pos _).le).trans ht
  have he := hazards_tame w S
  refine ⟨by positivity,fun μ => ?_,?_⟩
  · have hh := satFactor_bounds w S hn μ
    rw [abs_of_nonneg (pow_nonneg hh.1 _)]
    exact (pow_le_one₀ hh.1 hh.2).trans (le_add_of_nonneg_right (by positivity))
  intro μ ν b h
  have hh (μ : Law G) : |satFactor w S n μ| ≤ 1 :=
    (abs_of_nonneg (satFactor_bounds w S hn μ).1).le.trans (satFactor_bounds w S hn μ).2
  have hb := h.nn
  have hp := qn_pos n
  apply le_trans (abs_pow_sub_pow_le _ _ _)
  apply le_trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le (hh μ) (hh ν))))
  rw [satFactor,satFactor,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos hp,abs_sub_comm]
  have hk := mul_le_mul ht (he.close h) (abs_nonneg _) ht'
  linarith

def blend (w : Marks G F k) (n : ℕ) [NeZero n] (i j : ℕ) :=
  copies (rowCut w (n+1)) i ⊠ₘ wide (copies (rowCut w n) j)

theorem blend_new (w : Marks G F k) (i j : ℕ) :
    blend w n (i+1) j = blend w n i j ⊠ₘ rowCut w (n+1) := by
  rw [blend,blend,copies_succ,join_move]

theorem blend_old (w : Marks G F k) (i j : ℕ) :
    blend w n i (j+1) = blend w n i j ⊠ₘ wide (rowCut w n) := by
  rw [blend,blend,copies_succ,wide_join,join_assoc]

theorem blend_start (w : Marks G F k) (j : ℕ) :
    blend w n 0 j = wide (copies (rowCut w n) j) := by simp [blend]

theorem blend_finish (w : Marks G F k) (i : ℕ) :
    blend w n i 0 = copies (rowCut w (n+1)) i := by simp [blend]

def hybrid (w : Marks G F k) (n : ℕ) [NeZero n] (d i j : ℕ) :=
  oldPins (blend w n i j) d

def transfer (w : Marks G F k) (n : ℕ) (S : AddSubgroup G) (f : Law G → ℝ)
    (j : ℕ) (μ : Law G) := f μ * satFactor w S n μ ^ j

theorem hybrid_test (w : Marks G F k) (hn : k ≤ n+1) (hf : Tame f a)
    (d : ℕ) (S : AddSubgroup G) (m l j : ℕ) (ht : (j + (m:ℝ)) * qn n ≤ t) :
    |(hybrid w n d m l).E (signal S (transfer w n S f j)) -
      (hybrid w n d 0 (m+l)).E (signal S (transfer w n S f (j+m)))| ≤
      m * signalError G n k d (2*a*(1+t*(k*(k+1:ℝ)))) := by
  induction m generalizing l j with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at ht
    have hu := ih (l+1) (j+1) (by rw [Nat.cast_succ];linarith)
    have hv : j * qn n ≤ t := by
      have hh := mul_nonneg (show (0:ℝ) ≤ m+1 by positivity) (qn_pos n).le
      linarith
    have hs := signal_step w (blend w n m l) d (hf.mul (sat_power_tame w S hn hv)) S
    have he : (fun μ => f μ * satFactor w S n μ ^ j * satFactor w S n μ) =
        transfer w n S f (j+1) := by funext μ;rw [transfer,pow_succ,mul_assoc]
    rw [he] at hs
    rw [Nat.cast_succ,Nat.succ_add,show j + m.succ = j + 1 + m by omega,add_mul,one_mul,
      add_comm (_*_)]
    refine (abs_sub_le _ ((hybrid w n d m (l+1)).E (signal S (transfer w n S f (j+1)))) _).trans
      (add_le_add ?_ hu)
    rw [hybrid,hybrid,blend_new,blend_old]
    exact hs

end
end ModuleSAT


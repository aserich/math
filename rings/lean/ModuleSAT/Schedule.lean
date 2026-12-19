module
public import ModuleSAT.AddRows

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}

def spanAt (n : ℕ) := ⌊√(n:ℝ)⌋₊

theorem span_thin : Thin spanAt := by
  constructor
  · have hh : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (div_self (by positivity)).symm
    exact squeeze_zero (fun _ => by positivity)
      (fun n => div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg (n:ℝ))) (by positivity))
      (sublinear_sqrt hh)
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem span_step (n : ℕ) : spanAt (n+1) = spanAt n ∨ spanAt (n+1) = spanAt n + 1 := by
  have he : spanAt n ≤ spanAt (n+1) :=
    Nat.floor_mono (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
  have hh : spanAt (n+1) ≤ spanAt n + 1 := by
    unfold spanAt
    rw [← Nat.floor_add_one (Real.sqrt_nonneg _)]
    apply Nat.floor_mono
    rw [Real.sqrt_le_iff,Nat.cast_succ]
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),Real.sqrt_nonneg (n:ℝ)]⟩
  omega

theorem count_round (ht : 0 ≤ t) (n : ℕ) :
    |(countAt t n:ℝ) - t * n| ≤ 1 := by
  unfold countAt
  have he := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n))
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  linarith [Nat.lt_floor_add_one (t*n)]

def jump (t : ℝ) (n : ℕ) := countAt t (n+1) - countAt t n

theorem count_next (ht : 0 ≤ t) (n : ℕ) : countAt t (n+1) = countAt t n + jump t n := by
  have he : countAt t n ≤ countAt t (n+1) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) ht)
  exact (Nat.add_sub_of_le he).symm

theorem jump_bound (ht : 0 ≤ t) (n : ℕ) : jump t n ≤ ⌈t+2⌉₊ := by
  have he := (abs_le.mp (count_round ht (n+1))).2
  rw [count_next ht,Nat.cast_add,Nat.cast_succ] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  exact le_trans (b := t+2) (by linarith [(abs_le.mp (count_round ht n)).1]) (Nat.le_ceil _)

variable [NeZero n]

theorem more_pins (w : Marks G F k) (m d : ℕ) :
    volume w n m (d+1) ≤ volume w n m d := by
  rw [volume_eq,volume_eq]
  exact (sweep_below (f := pinned (copies (rowCut w n) m))
    (fun _ _ h => pinned_order _ h) d).2.size

theorem pin_change (w : Marks G F k) (m d : ℕ) (hf : Tame f a) :
    |view w n m (d+1) f - view w n m d f| ≤ 2*a/(d+2:ℝ) := by
  let P := copies (rowCut w n) m
  have he := sweep_tail (pinned P) (fun L => f (empirical L)) d
  change (d+2:ℝ) * (yard w n m (d+1)).E (fun L => f (empirical L)) =
    (d+1:ℝ) * (yard w n m d).E (fun L => f (empirical L)) +
      (pinned P (d+1)).E (fun L => f (empirical L)) at he
  rw [← view_eq,← view_eq] at he
  have hh := (pinned P (d+1)).abs_bound (f := fun L => f (empirical L)) fun _ => hf.size _
  have hu := view_size w n m d hf
  rw [le_div_iff₀ (by positivity)]
  have he' (x : ℝ) : |x| * ((d:ℝ)+2) = |x*((d:ℝ)+2)| := by rw [abs_mul,abs_of_pos (show (0:ℝ) < d+2 by positivity)]
  rw [he',abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hu).1,(abs_le.mp hu).2]

end
end ModuleSAT


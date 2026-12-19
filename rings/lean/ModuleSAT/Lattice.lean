module
public import ModuleSAT.Probes

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

variable [NeZero n]

def sample (w : Marks G F k) (n : ℕ) [NeZero n] (m : ℕ) (u : List (AddSubgroup G)) :=
  probes n u ⊠ₘ copies (rowCut w n) m

theorem sample_nil (w : Marks G F k) (m : ℕ) :
    sample w n m [] = copies (rowCut w n) m := by simp [sample,probes]

theorem sample_zero (w : Marks G F k) (u : List (AddSubgroup G)) :
    sample w n 0 u = probes n u := by simp [sample]

theorem sample_next (w : Marks G F k) (m : ℕ) (u : List (AddSubgroup G)) :
    sample w n (m+1) u = sample w n m u ⊠ₘ rowCut w n := by
  rw [sample,sample,copies_succ,join_assoc]

theorem sample_probe (w : Marks G F k) (m : ℕ) (u : List (AddSubgroup G)) (C : AddSubgroup G) :
    sample w n m (C::u) = sample w n m u ⊠ₘ unary n C := by
  rw [sample,sample,probes,join_move]

theorem sample_spread (w : Marks G F k) (m : ℕ) (u : List (AddSubgroup G)) :
    Spread (sample w n m u) (u.length * log (Nat.card G)^2 + m * log (Nat.card F)^2) :=
  (probes_spread u).join ((row_spread w).copies m)

def major (w : Marks G F k) (n : ℕ) [NeZero n] (a ε δ : ℝ) (d m : ℕ)
    (u : List (AddSubgroup G)) : Prop :=
  a * best w (m/a) (tally a u) ≤
    (smooth (sample w n m u) d).E hsize + d * log (Nat.card G) + u.length * ε + m * δ

theorem major_zero (ha : 0 < a) (hn : (n:ℝ) = a+1) (he : 0 ≤ ε) :
    major w n a ε δ d 0 u := by
  rw [major,Nat.cast_zero,zero_div,sample_zero]
  linarith [probes_lower (w := w) ha hn u,smooth_cost (probes n u) d,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) u.length) he]

theorem major_large (ha : 0 < a) (hd : 0 ≤ δ)
    (h : a * log (Nat.card G) ≤ u.length * ε) :
    major w n a ε δ d m u := by
  have he := mul_le_mul_of_nonneg_left (best_le w
    (show (0:ℝ) ≤ m/a by positivity) (tally_nn ha u)) ha.le
  refine he.trans (h.trans ?_)
  have hf := (smooth (sample w n m u) d).nonneg hsize_nonneg
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (group_nn G),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hd]

theorem against_probe (ha : 0 < a) (hh : ¬major w n a ε δ d m u)
    (hs : major w n a ε δ d m (C::u))
    (hf : update w (m/a) (tally a u) μ = μ)
    (hm : score w (m/a) (tally a u) μ = best w (m/a) (tally a u)) :
    bill (profile (smooth (sample w n m u) d)) C - bill μ C ≤ ε := by
  have hx := tally_nn ha u
  have hv := best_forward (by positivity) hx
    (le_add_of_nonneg_right (needle_nn C (show 0 ≤ 1/a by positivity))) hf
  rw [hm,add_sub_cancel_left,charge_needle] at hv
  have hl := mul_le_mul_of_nonneg_left hv ha.le
  rw [mul_sub,← mul_assoc a (1/a),mul_one_div,div_self ha.ne',one_mul] at hl
  rw [major,tally,List.length_cons,Nat.cast_succ,sample_probe,smooth_join] at hs
  rw [major,not_le] at hh
  rw [profile_fee,← probe_gap]
  linarith

theorem against_row (ha : 0 < a)
    (hh : ¬major w n a ε δ d (m+1) u)
    (hs : major w n a ε δ d m u)
    (hf : update w ((m+1:ℕ)/a) (tally a u) μ = μ)
    (hm : score w ((m+1:ℕ)/a) (tally a u) μ = best w ((m+1:ℕ)/a) (tally a u)) :
    gain w μ + δ < (smooth (sample w n m u) d).E hsize -
      (smooth (sample w n (m+1) u) d).E hsize := by
  have hv := best_back (by positivity) (tally_nn ha u) (show (0:ℝ) ≤ m/a by positivity) hf
  rw [hm] at hv
  have hl := mul_le_mul_of_nonneg_left hv ha.le
  rw [mul_sub,← mul_assoc a (_-_),show a * ((m:ℝ)/a - ↑(m+1:ℕ)/a) = -1 from by
    rw [Nat.cast_succ];field_simp;ring] at hl
  rw [major] at hs
  rw [major,not_le] at hh
  rw [Nat.cast_succ] at hh hl
  linarith

end
end ModuleSAT


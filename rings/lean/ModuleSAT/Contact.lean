module
public import ModuleSAT.Lattice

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

theorem major_step (ha : 0 < a) (hl : 0 < l)
    (hb : Spread (sample w n m u) b)
    (hd : k * ε + slack G k b d l ≤ δ)
    (hr : major w n a ε δ d m u)
    (hp : ∀ C, major w n a ε δ d (m+1) (C::u)) :
    major w n a ε δ d (m+1) u := by
  by_contra hh
  obtain ⟨μ,hf,hm,_⟩ := chosen w (show (0:ℝ) ≤ ↑(m+1:ℕ)/a by positivity) (tally_nn ha u)
  have he := against_row ha hh hr hf hm
  have hc := gain_est w (fun C => against_probe ha hh (hp C) hf hm)
  rw [sample_next] at he hc
  linarith [row_final hb d hl w]

theorem major_all (ha : 0 < a) (hn : (n:ℝ) = a+1) (he : 0 < ε) (hl : 0 < l)
    (hb : a * log (Nat.card G) / ε * log (Nat.card G)^2 + m * log (Nat.card F)^2 ≤ b)
    (hd : 0 ≤ δ) (hg : k * ε + slack G k b d l ≤ δ)
    (u : List (AddSubgroup G)) : major w n a ε δ d m u := by
  induction m generalizing u with
  | zero => exact major_zero ha hn he.le
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hb
    have hr := ih (by linarith [sq_nonneg (log (Nat.card F))])
    obtain ⟨r,hcut⟩ := exists_nat_gt (a * log (Nat.card G) / ε)
    suffices h : ∀ j : ℕ, ∀ v : List (AddSubgroup G), r ≤ v.length+j →
        major w n a ε δ d (m+1) v from h r u (by omega)
    intro j
    induction j with
    | zero =>
      intro v hv
      apply major_large ha hd
      exact (div_le_iff₀ he).mp (hcut.le.trans (Nat.cast_le.mpr (by omega)))
    | succ j ih' =>
      intro v hv
      rcases le_total (a * log (Nat.card G)) (v.length * ε) with h|h
      · exact major_large ha hd h
      have hh := (le_div_iff₀ he).mpr h
      have hs := mul_le_mul_of_nonneg_right hh (sq_nonneg (log (Nat.card G)))
      have hp := (sample_spread (n := n) w m v).weaken
        (show v.length * log (Nat.card G)^2 + m * log (Nat.card F)^2 ≤ b from by
          linarith [sq_nonneg (log (Nat.card F))])
      exact major_step ha hl hp hg (hr v) (fun C => ih' _ (by simp; omega))

theorem slack_nn (G : Type) [AddCommGroup G] [Finite G] (k : ℕ) (b : ℝ) (d l : ℕ) :
    0 ≤ slack G k b d l := by
  have hp := group_nn G
  unfold slack deviation fog
  positivity

def rankMean (w : Marks G F k) (n : ℕ) [NeZero n] (m : ℕ) :=
  (copies (rowCut w n) m).E hsize

theorem finite_lower (w : Marks G F k) (d : ℕ)
    (ha : 0 < a) (hn : (n:ℝ) = a+1) (he : 0 < ε) (hl : 0 < l)
    (hb : a * log (Nat.card G) / ε * log (Nat.card G)^2 + m * log (Nat.card F)^2 ≤ b) :
    a * best w (m/a) 0 ≤ rankMean w n m + d * log (Nat.card G) +
      m * (k * ε + slack G k b d l) := by
  have hh := major_all (w := w) ha hn he hl hb
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) (slack_nn G k b d l)) le_rfl []
  simp only [major,sample_nil,tally,List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hh
  exact hh.trans (add_le_add (add_le_add (smooth_order _ d).size le_rfl) le_rfl)

end
end ModuleSAT


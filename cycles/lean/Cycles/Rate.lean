module
public import Cycles.FKEnergy
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Real Finset
open scoped Classical

def constant (q w : ℝ) (d : ℕ) :=
  8 * ((d:ℝ) * (1 + (costBound q w)^2) + log q)

theorem radius_fit (s : ℕ) (hs : 1 ≤ s) :
    (2 * s.sqrt + 1) * (s.sqrt - 1) ≤ 2 * s + 1 := by
  have hp : 1 ≤ s.sqrt := Nat.sqrt_pos.mpr hs
  have he : s.sqrt - 1 + 1 = s.sqrt := by omega
  nlinarith [Nat.sqrt_le s,congrArg (fun n => (2*s.sqrt+1)*n) he]

theorem log_radius (s : ℕ) (hs : 1 ≤ s) :
    log (2+(s:ℝ)) ≤ 8 * √(s.sqrt:ℝ) := by
  have hk : (1:ℝ) ≤ (s.sqrt:ℝ) := by exact_mod_cast (show 1 ≤ s.sqrt from Nat.sqrt_pos.mpr hs)
  have he : (s:ℝ) ≤ (s.sqrt:ℝ) * (s.sqrt:ℝ) + s.sqrt + s.sqrt :=
    by exact_mod_cast Nat.sqrt_le_add s
  have hn : 0 < (s.sqrt:ℝ) := zero_lt_one.trans_le hk
  have hc : 2 + (s:ℝ) ≤ (2 * √(s.sqrt:ℝ))^4 := by
    rw [mul_pow,show (4:ℕ) = 2*2 by rfl,pow_mul (√(s.sqrt:ℝ)) 2 2,Real.sq_sqrt hn.le]
    norm_num
    nlinarith [sq_nonneg ((s.sqrt:ℝ)-1)]
  have h := log_le_log (by positivity) hc
  rw [log_pow] at h
  norm_num at h
  linarith [log_le_sub_one_of_pos (show 0 < 2 * √(s.sqrt:ℝ) by positivity)]

variable (G : Graph) {q w : ℝ} {d : ℕ}

theorem rate (hq : 1 < q) (w : ℝ) (hd : G.bounded d) (s : ℕ) (hs : 1 ≤ s) :
    (2*G.m * (1+costBound q w ^ 2) / √(s.sqrt:ℝ) + G.n / s.sqrt * log q) / G.n ≤
      constant q w d / log (2 + (s:ℝ)) := by
  let t := √(s.sqrt:ℝ)
  let c := (d:ℝ) * (1 + costBound q w ^ 2) + log q
  have hq' := log_pos hq
  have hc : 0 ≤ c := by unfold c; positivity
  have hn := G.n_pos
  have hk : (1:ℝ) ≤ (s.sqrt:ℝ) := by exact_mod_cast (show 1 ≤ s.sqrt from Nat.sqrt_pos.mpr hs)
  have ht : 0 < t := sqrt_pos.mpr (zero_lt_one.trans_le hk)
  have ht' : t ≤ (s.sqrt:ℝ) := sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [sq_nonneg ((s.sqrt:ℝ)-1)]⟩
  have hr := G.edges_bound hd
  have hlog : 0 < log (2+(s:ℝ)) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) s])
  calc
    _ ≤ ((d*G.n)*(1+costBound q w^2)/t + G.n/t * log q) / G.n := by
      apply div_le_div_of_nonneg_right _ hn.le
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) ht.le)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hn.le ht ht') hq'.le)
    _ = c / t := by unfold c; field_simp
    _ ≤ 8*c / log (2+(s:ℝ)) := by
      rw [div_le_div_iff₀ ht hlog]
      nlinarith only [mul_le_mul_of_nonneg_left (log_radius s hs) hc]

theorem scan_rate (hq : 1 < q) (hw : 0 < w) (hd : G.bounded d) (s : ℕ) (hs : 1 ≤ s) :
    ∃ L : ScanLaw G.E Bool, G.net.frame.Causal (2*s+1) L.θ ∧
      G.P q w ≤ L.value (G.energy q w) / G.n + constant q w d / log (2 + (s:ℝ)) := by
  obtain ⟨L,hc,he⟩ := G.approximate_scan hq hw (Nat.sqrt_pos.mpr hs)
    s _ (Nat.sqrt_pos.mpr hs) (radius_fit s hs)
  refine ⟨L,hc,?_⟩
  rw [add_assoc] at he
  refine (div_le_div_of_nonneg_right he G.n_pos.le).trans ?_
  rw [add_div]
  exact add_le_add le_rfl (G.rate hq w hd s hs)

end
end Cycles.Graph

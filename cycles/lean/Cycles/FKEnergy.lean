module
public import Cycles.LocalComponents
public import Cycles.Binary
public import Cycles.EdgeDensity
public import Cycles.Approximation

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real
open scoped Classical

variable (G : Graph) (q w : ℝ)

def energy (y : G.E → Bool) :=
  (G.k (active y) : ℝ) * log q + log w * (active y).card

def approx (K : ℕ) (A : Finset G.E) :=
  G.softK K A * log q + log w * A.card

def costBound (q w : ℝ) := log q + |log w|

variable {q w} {K : ℕ}

theorem energy_partition (hq : 0 < q) (hw : 0 < w) : partition (G.energy q w) = G.Z q w := by
  have he := G.Z_exp hq (log w)
  rw [exp_log hw] at he
  exact (Equiv.sum_comp (activeEquiv G.E) (fun A => exp ((G.edges q).energy (log w) A))).trans he

theorem approx_range (hq : 1 < q) (w : ℝ) (K : ℕ) (y : G.E → Bool) :
    G.approx q w K (active y) ≤ G.energy q w y ∧
      G.energy q w y ≤ G.approx q w K (active y) + G.n / K * log q := by
  obtain ⟨hl,hu⟩ := softK_gap K (active y)
  unfold approx energy
  constructor <;> linarith only [mul_nonneg hl (log_pos hq).le,mul_le_mul_of_nonneg_right hu (log_pos hq).le]

theorem approx_insert (q w : ℝ) {A : Finset G.E} {i : G.E} (hi : i ∉ A) (K : ℕ) :
    G.approx q w K (insert i A) - G.approx q w K A =
    (G.softK K (insert i A) - G.softK K A) * log q + log w := by
  rw [approx,approx,card_insert_of_notMem hi,Nat.cast_succ]
  ring

theorem approx_super (hq : 1 < q) (w : ℝ) (K : ℕ) :
    Attractive (G.approx q w K ∘ active) := by
  apply active_super
  intro s t h i hi
  rw [G.approx_insert _ _ (fun e => hi (h e)),G.approx_insert _ _ hi]
  exact add_le_add (mul_le_mul_of_nonneg_right (softK_inc K h i) (log_pos hq).le) le_rfl

theorem approx_local (hq : 1 < q) (w : ℝ) (hK : 0 < K) :
    LocalCost G.net.frame (G.approx q w K ∘ active) (2*K+1) (costBound q w) := by
  have hq' := (log_pos hq).le
  apply binary_local _ _ _ _ (add_nonneg hq' (abs_nonneg _))
  · intro A i hi
    rw [G.approx_insert _ _ hi]
    obtain ⟨hl,hu⟩ := softK_diff_bounds K A i
    refine (abs_add_le ..).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_nonneg hq']
    exact mul_le_of_le_one_left hq' (abs_le.mpr ⟨hl,hu.trans zero_le_one⟩)
  · rintro i j e ⟨R,h,he⟩ A B hi hj ha
    rw [G.approx_insert _ _ hi,G.approx_insert _ _ hj]
    have hh : Aligned R A B := by
      intro a b hab
      rw [← he hab]
      exact ha a (h.vars.src hab)
    rw [local_diff hK h hh]

theorem approximate_scan (hq : 1 < q) (hw : 0 < w) (hK : 0 < K)
    (s m : ℕ) (hm : 0 < m) (hs : (2*K+1)*(m-1) ≤ 2*s+1) :
    ∃ L : ScanLaw G.E Bool, G.net.frame.Causal (2*s+1) L.θ ∧
    log (G.Z q w) ≤ L.value (G.energy q w) +
      2 * G.m * (1+(costBound q w)^2) / √(m:ℝ) + G.n / K * log q := by
  obtain ⟨L,hc,he⟩ := ScanLaw.finite_comparison (G.approx_local hq w hK)
    (G.approx_super hq w K) (fun y => (G.approx_range hq w K y).1)
    (fun y => (G.approx_range hq w K y).2) _ m hm hs
  refine ⟨L,hc,?_⟩
  rw [energy_partition G (zero_lt_one.trans hq) hw,Fintype.card_bool,Nat.cast_ofNat] at he
  exact he

end
end Cycles.Graph

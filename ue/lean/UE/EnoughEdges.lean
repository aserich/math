module
public import UE.MoreEdges

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {A M V D : Type} [Fintype A] [Fintype M] [Fintype V] [Fintype D]
  {k n m l j q : ℕ} {a b c t r p s ε δ : ℝ} {W : Rules A M k}
variable [DecidableEq A] [DecidableEq V]

theorem triples_le (hk : 3 ≤ k) (hn : 2*k ≤ n) : n.choose 3 ≤ n.choose k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem enough (hk : 3 ≤ k) (hn : 2*k ≤ n) : (n:ℝ)^3 ≤ 24 * n.choose k := by
  have he : ((n-2:ℕ):ℝ)*(((n-1:ℕ):ℝ)*(n:ℝ)) = 6 * (n.choose 3:ℝ) := by
    have hu := Nat.descFactorial_eq_factorial_mul_choose n 3
    norm_num [Nat.descFactorial_succ,Nat.factorial] at hu
    exact_mod_cast hu
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega : 1 ≤ n)] at he
  push_cast at he
  have hv : (n.choose 3:ℝ) ≤ n.choose k := by exact_mod_cast triples_le hk hn
  have ht : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hy : (n:ℝ)/2*((n:ℝ)/2*n) ≤ (n-2:ℝ)*((n-1:ℝ)*n) := by
    gcongr <;> linarith
  linarith only [hv,he,hy]

theorem many_edges (hk : 3 ≤ k) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2*k ≤ n ∧ ∀ {m : ℕ}, (m:ℝ) ≤ a*n →
      m ≤ n.choose k ∧ 2*(m:ℝ)^2 ≤ n.choose k := by
  filter_upwards [eventually_ge_atTop (2*k),size_top.eventually (eventually_ge_atTop (48*a^2))]
    with n hn hv
  refine ⟨hn,?_⟩
  intro m hm
  have hc : 2*(m:ℝ)^2 ≤ n.choose k := by
    have hq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hm 2
    have hb := mul_le_mul_of_nonneg_right hv (sq_nonneg (n:ℝ))
    linarith only [hq,hb,enough hk hn]
  exact ⟨(show m ≤ 2*m^2 by nlinarith).trans (by exact_mod_cast hc),hc⟩

theorem simple_transfer (hk : k ≤ Fintype.card V) [Nonempty V] [NeZero q]
    (hm : m ≤ Fintype.card (Slice V k)) (hm' : 2*(m:ℝ)^2 ≤ Fintype.card (Slice V k))
    (H : Finset (V → Fin q) → Prop)
    (hp : chance (law (entire q k) .distinct V m) (fun X => H (pool (entire q k) X)) ≤ δ/2) :
    simpleMean H m k ≤ δ := by
  have : Nonempty (Slice V k) := slice_ne hk
  have ht := sample_bound H hk hm
  have hs : 1/2 ≤ distinctChance (Slice V k) m := by
    refine le_trans ?_ (distinct_lower _ _)
    have hg : (m:ℝ)^2/Fintype.card (Slice V k) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hh : 0 ≤ simpleMean H m k :=
    div_nonneg (sum_nonneg (fun _ _ => assess_nn _ _)) (by positivity)
  linarith only [ht,hp,mul_le_mul_of_nonneg_right hs hh]

end
end UE


module
public import UE.Separate

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}
variable {A : Type} [Fintype A] {L : UE.Dist A} {U : A → UE.Dist V}
  {D' R' : UE.Dist (Row V k)}
variable [DecidableEq A] {z : V → A}

theorem volume_overflow (P : UE.Dist V) (ht : 0 ≤ t)
    (hu : ∀ i : ℕ, (i:ℝ) ≤ t → volume P k i 0 ≤ a) (l : ℕ) :
    volume P k l 0 ≤ a + (|(l:ℝ)-t| + 1) := by
  by_cases hl : l ≤ (t:ℝ)
  · exact (hu _ hl).trans (le_add_of_nonneg_right (by positivity))
  let r := ⌊t⌋₊
  have hr : (r:ℝ) ≤ t := Nat.floor_le ht
  have hr' : t < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : r ≤ l := by exact_mod_cast hr.trans (le_of_not_ge hl)
  have he := (rows_many P k r 0 (l-r)).2
  rw [Nat.add_sub_of_le hh,Nat.cast_sub hh] at he
  linarith only [he,hu r hr,hr',le_abs_self ((l:ℝ)-t)]

theorem coalition_bound (hs : ∀ a v, 0 < U a v → z v = a) (L : UE.Dist A)
    (hu : ∀ a (i : ℕ), (i:ℝ) ≤ m*L a → volume (U a) k i 0 ≤ ε * hist z a) :
    (iid (coalition L U k) m).E (hall 1) ≤ ε * Fintype.card V +
      Fintype.card A * (√(m:ℝ)+1) := by
  refine (coalition_cost hs L k m).trans ?_
  have hb (a) : (iid L m).E (fun x => volume (U a) k (hist x a) 0) ≤
      ε * hist z a + (√(m:ℝ)+1) := by
    refine ((iid L m).mono (fun x => volume_overflow _
      (mul_nonneg (Nat.cast_nonneg _) (L.nn a)) (hu a) (hist x a))).trans ?_
    simp only [Dist.add,Dist.const]
    gcongr
    exact hist_error _ _ _
  refine (sum_le_sum (s := univ) (fun a _ => hb a)).trans_eq ?_
  rw [sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul]
  exact congrArg (fun u : ℕ => ε*u + Fintype.card A*(√(m:ℝ)+1)) (hist_total z)

theorem coalition_small (A : Type) [Fintype A] [DecidableEq A] (hc : Safe k c) (h0 : 0 ≤ c)
    (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = n → ∀ {m : ℕ}, m ≤ n → ∀ (z : V → A) (L : UE.Dist A)
      (U : A → UE.Dist V), (∀ a v, 0 < U a v → z v = a) →
      (∀ a, Flat (U a) (hist z a)) → (∀ a, t*n ≤ (hist z a:ℝ)) →
      (∀ a, m*L a ≤ c*hist z a) → (iid (coalition L U k) m).E (hall 1) ≤ ε * n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (subcritical hc h0 (half_pos he))
  have hr : Tendsto (fun n : ℕ => Fintype.card A*(√(n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
    have hl := ((sqrt_ratio 1).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop size_top)).const_mul (Fintype.card A:ℝ)
    simpa only [one_mul,← add_div,← mul_div_assoc,zero_add,mul_zero] using hl
  filter_upwards [hr.eventually (gt_mem_nhds (half_pos he)),
    (size_top.const_mul_atTop ht).eventually (eventually_ge_atTop (N:ℝ)),
    eventually_gt_atTop 0] with n hn hn' hn0
  intro V _ _ hv m hm z L U hs hf hl hq
  have hu (a) (i : ℕ) (hi : (i:ℝ) ≤ m*L a) : volume (U a) k i 0 ≤ ε / 2 * hist z a := by
    have hna : N ≤ hist z a := by exact_mod_cast hn'.trans (hl a)
    exact hN _ hna _ (hf a) i (hi.trans (hq a))
  refine (coalition_bound hs L hu).trans ?_
  rw [hv]
  have hl' : Fintype.card A*(√(m:ℝ)+1) ≤ Fintype.card A*(√(n:ℝ)+1) := by gcongr
  linarith only [hl',(div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn]

end
end UE


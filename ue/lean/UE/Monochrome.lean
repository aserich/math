module
public import UE.ColorRows

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]

omit [DecidableEq A] in
theorem phi_close (W : Rules A M k) (hk : 0 < k) (P : UE.Dist A) :
    |W.phi P - (Fintype.card A:ℝ)⁻¹| ≤ k * diff P (uniformLaw A) := by
  rw [← W.phi_uniform hk]
  exact iid_diff _ _ W.good_mem

omit [DecidableEq A] [Fintype A] [Nonempty A] in
theorem Rules.prod_mem (W : Rules A M k) {r : A → ℝ}
    (hr : ∀ a, r a ∈ Set.Icc (0:ℝ) 1) (v : Row A k) :
    W.good v * ∏ i, r (v i) ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 ≤ ∏ i, r (v i) := prod_nonneg fun _ _ => (hr _).1
  exact ⟨mul_nonneg (W.good_mem _).1 hn,(mul_le_of_le_one_left hn (W.good_mem _).2).trans
    (prod_le_one₀ (fun _ _ => (hr _).1) (fun _ _ => (hr _).2))⟩

theorem planted_domination (W : Rules A M k) (hk : 2 ≤ k) (h : ∀ a, 0 < empirical z a) :
    Dominates (coalition (uniformLaw A) (fun a => members z a (h a)) k) (planted W z)
      (2*Fintype.card A*k * diff (empirical z) (uniformLaw A)) := by
  intro S
  let r (a) := rateIn (members z a (h a)) S
  let u := uniformLaw A
  let q := (Fintype.card A:ℝ)
  let d := diff (empirical z) u
  let y := (planted W z).E fun x => inside x S
  have hy : y ∈ Set.Icc (0:ℝ) 1 := (planted W z).bounds fun x => (inside_gain x).bounds S
  have ht : q⁻¹ * y ≤ W.phi (empirical z) * y + k*d := by
    have hu : q⁻¹ - W.phi (empirical z) ≤ k*d :=
      (neg_sub _ _).symm.trans_le ((neg_le_abs _).trans (phi_close W (by omega) _))
    have hd : 0 ≤ (k:ℝ)*d := mul_nonneg (by positivity) (diff_nn _ _)
    linarith only [mul_le_mul_of_nonneg_right hu hy.1,mul_le_of_le_one_right hd hy.2]
  have hi : W.phi (empirical z) * y -
      (iid u k).E (fun v => W.good v * ∏ i, r (v i)) ≤ k*d := by
    unfold y
    rw [planted_inside W h S]
    exact (le_abs_self _).trans (iid_diff (empirical z) u (W.prod_mem (r := r) (fun a => rate_mem (members z a (h a)) S)))
  have ha := W.on_product hk (r := r) (fun a => (rate_mem (members z a (h a)) S).1)
  rw [coalition_inside]
  change y ≤ u.E (fun a => r a ^ k) + 2*q*k*d
  have hq : 0 < q := by unfold q; positivity
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hq)
  rw [mul_add,show q⁻¹*(2*q*k*d) = 2*(k*d) from by field_simp]
  change _ ≤ q⁻¹ * u.E (fun a => r a ^ k) + _
  change (iid u k).E (fun v => W.good v * ∏ i, r (v i)) ≤ q⁻¹ * u.E _ at ha
  linarith only [ht,hi,ha]

end
end UE


module
public import UE.Degree

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {R : UE.Dist (Row V k)}

def tiny (A : Type) [Fintype A] (k : ℕ) := (Fintype.card A:ℝ)⁻¹ / (2*k)

theorem tiny_pos (A : Type) [Fintype A] [Nonempty A] (hk : 0 < k) : 0 < tiny A k := by
  unfold tiny; positivity

omit [DecidableEq V] [DecidableEq A] in
theorem tiny_phi (W : Rules A M k) (hk : 0 < k) (h : diff P (uniformLaw A) ≤ tiny A k) :
    (Fintype.card A:ℝ)⁻¹/2 ≤ W.phi P := by
  have he := (le_div_iff₀ (by positivity : 0 < 2*(k:ℝ))).mp h
  linarith only [he,(abs_le.mp (phi_close W hk P)).1]

omit [DecidableEq A] in
theorem Near.light (h : Near W (tiny A k) R) (hk : 0 < k) :
    Light R (2*Fintype.card A*k) := by
  intro v
  have hq : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  rcases h with rfl|⟨z,hz,rfl⟩
  · exact (regular_light (V := V) k v).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  let f (u : Row V k) := (hist u v:ℝ)
  have he : W.phi (empirical z) * (planted W z).E f ≤ (iid (uniformLaw V) k).E f := by
    rw [planted_E]
    exact Dist.mono _ (fun u => mul_le_of_le_one_left (Nat.cast_nonneg _) (W.good_mem _).2)
  have hh : W.phi (empirical z)*((planted W z).E f * Fintype.card V) ≤ k := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (regular_light _ _)
  have hl := mul_le_mul_of_nonneg_right (tiny_phi W hk hz)
    (mul_nonneg ((planted W z).nonneg (f := f) fun _ => Nat.cast_nonneg _)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card V)))
  have ht := hl.trans hh
  change (planted W z).E f * Fintype.card V ≤ _
  field_simp at ht
  linarith only [ht]

omit [Nonempty V] in
theorem Market.mean_regret (d : Market k) (hl : Light R c)
    (ha : 0 ≤ a) (hm : (m:ℝ) ≤ a*Fintype.card V)
    (hs : 1 + d.T*d.γ^2*sizeBudget k a c ≤ ε*(2*d.γ*d.T)) :
    (iid R m).E d.regret ≤ ε * Fintype.card V := by
  have hg := d.hg
  have hT := d.hT
  unfold Market.regret
  simp only [Dist.div,Dist.add,Dist.left,Dist.const]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (hl.budget ha hm)
    (show 0 ≤ d.T*d.γ^2 by positivity),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

omit [Nonempty V] in
theorem Market.regret_nn (d : Market k) (x : Table V m k) : 0 ≤ d.regret x := by
  have hg := d.hg
  unfold regret;positivity

end
end UE


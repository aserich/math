module
public import UE.Monochrome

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

def Near (W : Rules A M k) (δ : ℝ) (R : UE.Dist (Row V k)) :=
  R = iid (uniformLaw V) k ∨ ∃ z : V → A, diff (empirical z) (uniformLaw A) ≤ δ ∧
    R = planted W z

omit [DecidableEq V] [DecidableEq A] in
theorem Near.shrink {u : ℝ} (h : Near W u R) (he : u ≤ δ) : Near W δ R := by
  rcases h with h|⟨z,hz,rfl⟩
  · exact Or.inl h
  exact Or.inr ⟨z,hz.trans he,rfl⟩

omit [DecidableEq V] [DecidableEq A] in
theorem empirical_lower {u : ℝ} (h : diff (empirical z) (uniformLaw A) ≤ u)
    (a : A) : (Fintype.card A:ℝ)⁻¹ - u ≤ empirical z a := by
  have hh : |empirical z a - (Fintype.card A:ℝ)⁻¹| ≤ u := (diff_le _ _ a).trans h
  linarith only [(abs_le.mp hh).1]

omit [DecidableEq V] [DecidableEq A] in
theorem margin_choice (A : Type) [Fintype A] [Nonempty A] (hk : 0 < k)
    (h0 : 0 ≤ a) (ha : a < c) (he : 0 < ε) :
    ∃ δ > 0, 0 < (Fintype.card A:ℝ)⁻¹ - δ ∧
      a*(Fintype.card A:ℝ)⁻¹ ≤ c*((Fintype.card A:ℝ)⁻¹ - δ) ∧
      2*Fintype.card A*k*δ ≤ ε := by
  let q := (Fintype.card A:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hc := h0.trans_lt ha
  have hx := mul_pos (sub_pos.mpr ha) (inv_pos.mpr hq)
  let δ := min (q⁻¹/2) (min (((c-a)*q⁻¹)/c) (ε/(2*q*k)))
  refine ⟨δ,by unfold δ; positivity,?_,?_,?_⟩
  · have hh : δ ≤ q⁻¹/2 := min_le_left _ _
    change 0 < q⁻¹-δ
    linarith only [hh,inv_pos.mpr hq]
  · have hh : δ ≤ (c-a)*q⁻¹/c := (min_le_right _ _).trans (min_le_left _ _)
    change a*q⁻¹ ≤ c*(q⁻¹-δ)
    linarith only [(le_div_iff₀ hc).mp hh]
  · have hh : δ ≤ ε/(2*q*k) := (min_le_right _ _).trans (min_le_right _ _)
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh)

theorem submodel (W : Rules A M k) (hk : 2 ≤ k) (hc : Safe k c)
    (h0 : 0 ≤ a) (ha : a < c) (ht : 0 < t) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n →
      ∀ R, Near W δ (V := V) R → ∃ D' : UE.Dist (Row V k),
        Wide D' t ((Fintype.card A:ℝ)⁻¹*t^k) ∧ Dominates D' R ε ∧
        (iid D' m).E (hall 1) ≤ ε * n := by
  obtain ⟨u,hu,hu',hv,hw⟩ := margin_choice A (k := k) (by omega) h0 ha he
  have h0' := h0.trans ha.le
  refine ⟨u,hu,?_⟩
  filter_upwards [coalition_small A hc h0' hu' he,subcritical hc h0' he] with n hl hs
  intro V _ _ _ hn m hm R hR
  have hm' : m ≤ n := by
    exact_mod_cast hm.trans (mul_le_of_le_one_left (by positivity) (ha.trans hc.1).le)
  rcases hR with rfl|⟨z,hz,rfl⟩
  · refine ⟨_,?_,fun S => le_add_of_nonneg_right he.le,?_⟩
    · intro S h
      rw [inside_E,uniformLaw,mass_unif]
      have hq : (Fintype.card A:ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (Fintype.card_pos (α := A)))
      exact (mul_le_of_le_one_left (by positivity) hq).trans
        (pow_le_pow_left₀ ht.le ((le_div_iff₀ (by positivity)).mpr h) k)
    rw [← volume_zero]
    exact hs _ (hn ▸ flat_unif (V := V)) m (hm.trans
      (mul_le_mul_of_nonneg_right ha.le (by positivity)))
  have hp (b) := hu'.trans_le (empirical_lower hz b)
  refine ⟨_,members_wide hp ht.le k,fun S => (planted_domination W hk hp S).trans
    (add_le_add_right ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hw) _),?_⟩
  refine hl hn hm' z _ _ (fun b => members_in (hp b)) (fun b => members_flat (hp b)) ?_ ?_
  · intro b
    rw [← hn,← empirical_count]
    exact mul_le_mul_of_nonneg_right (empirical_lower hz b) (by positivity)
  intro b
  rw [← empirical_count,hn,← mul_assoc]
  have hi := hv.trans (mul_le_mul_of_nonneg_left (empirical_lower hz b) h0')
  exact (mul_le_mul_of_nonneg_right hm ((uniformLaw A).nn b)).trans
    ((mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right hi (by positivity)))

end
end UE


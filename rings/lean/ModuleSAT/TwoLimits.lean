module
public import ModuleSAT.RareStops

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {f g : ℝ → ℕ → ℝ} {a b : ℝ}

/-- The order of limits is important. The width is fixed while n grows. -/
def Negligible (f : ℝ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, f δ n < ε

theorem small_pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin

theorem Negligible.add (hf : Negligible f) (hg : Negligible g) :
    Negligible (fun δ n => f δ n + g δ n) := by
  intro ε he
  filter_upwards [hf _ (half_pos he),hg _ (half_pos he)] with δ h₁ h₂
  filter_upwards [h₁,h₂] with n hn hm
  linarith

theorem Negligible.mono (hg : Negligible g)
    (h : ∀ δ, 0 < δ → ∀ᶠ n in atTop, f δ n ≤ g δ n) : Negligible f := by
  intro ε he
  filter_upwards [hg _ he,small_pos] with δ hh hd
  filter_upwards [hh,h δ hd] with n h₁ h₂
  exact h₂.trans_lt h₁

theorem negligible_sum {I : Type} (s : Finset I) {u : I → ℝ → ℕ → ℝ}
    (hu : ∀ i, Negligible (u i)) :
    Negligible (fun δ n => ∑ i ∈ s, u i δ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro ε he;simp [he]
  | @insert i s hi ih => simp only [sum_insert hi];exact (hu i).add ih

theorem negligible_zero (h : ∀ δ, 0 < δ → Vanishes (f δ)) : Negligible f := by
  intro ε he
  filter_upwards [small_pos] with δ hd
  exact (show Tendsto _ _ _ from h δ hd).eventually_lt_const he

theorem negligible_line (a : ℝ)
    (h : ∀ δ, 0 < δ → Tendsto (f δ) atTop (𝓝 (a * δ))) : Negligible f := by
  intro ε he
  have hh : Tendsto (fun δ : ℝ => a * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).const_mul a
  filter_upwards [hh.eventually_lt_const he,small_pos] with δ hh' hd
  exact (h δ hd).eventually_lt_const hh'

theorem Negligible.vanish {u : ℕ → ℝ} (hf : Negligible f) (hn : ∀ n, 0 ≤ u n)
    (h : ∀ δ, 0 < δ → ∀ᶠ n in atTop, u n ≤ f δ n) : Vanishes u := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (hn _),?_⟩
  intro ε he
  obtain ⟨δ,h₁,h₂⟩ := ((hf ε he).and small_pos).exists
  filter_upwards [h₁,h δ h₂] with n hh hh'
  exact hh'.trans_lt hh

theorem compact_gap {X : Type} [TopologicalSpace X] [CompactSpace X]
    {K : Set X} {r : X → ℝ} (hk : IsClosed K)
    (hr : Continuous r) (hp : ∀ x ∈ K, 0 < r x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ r x := by
  by_cases hh : K.Nonempty
  · obtain ⟨x,hx,he⟩ := hk.isCompact.exists_isMinOn hh hr.continuousOn
    exact ⟨_,hp x hx,fun _ hy => he hy⟩
  exact ⟨1,one_pos,fun x hx => (hh ⟨x,hx⟩).elim⟩

theorem test_zero {X : ℕ → Type} [∀ n, Fintype (X n)] {p : ∀ n, Dist (X n)}
    {A : ∀ n, X n → Prop} {g : ∀ n, X n → ℝ}
    (h : Vanishes (fun n => (p n).E (g n))) (ha : 0 < a)
    (hn : ∀ n x, 0 ≤ g n x) (hh : ∀ n x, 0 < p n x → A n x → a ≤ g n x) :
    Vanishes (fun n => chance (p n) (A n)) := by
  apply (h.right a⁻¹).bound
  refine Eventually.of_forall fun n => ?_
  rw [abs_of_nonneg (chance_nn _ _),← div_eq_mul_inv,le_div_iff₀ ha]
  exact chance_below _ (hn n) (hh n)

end
end ModuleSAT


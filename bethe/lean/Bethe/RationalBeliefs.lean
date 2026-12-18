module
public import Bethe.WordBound
public import Bethe.Frequencies

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
variable {G : Graph} {X : Type} [Fintype X]

structure Trial (G : Graph) (p : G.V → X → ℝ) (r : G.E → X × X → ℝ) : Prop
    extends Consistent G 1 p r where
  prob : ∀ i x, 0 ≤ p i x
  joint : ∀ e x, 0 ≤ r e x

theorem approximate {p : G.V → X → ℝ} {r : G.E → X × X → ℝ} (h : Trial G p r) :
    ∃ (m : ℕ → ℕ) (u : ℕ → G.V → X → ℕ) (v : ℕ → G.E → X × X → ℕ),
      Tendsto m atTop atTop ∧ (∀ k, 0 < m k) ∧ (∀ k, Consistent G (m k) (u k) (v k)) ∧
      (∀ i x, Tendsto (fun k => massAt (m k) (u k i) x) atTop (𝓝 (p i x))) ∧
      (∀ e x, Tendsto (fun k => massAt (m k) (v k e) x) atTop (𝓝 (r e x))) := by
  let I := (G.V × X) ⊕ (G.E × (X × X)) ⊕ Unit
  let s : I → ℝ := Sum.elim (Function.uncurry p) (Sum.elim (Function.uncurry r) (fun _ => 1))
  let o : I := .inr (.inr ())
  have hs : ∀ i, 0 ≤ s i := by
    rintro (⟨i,x⟩|⟨e,x⟩|a)
    · exact h.prob i x
    · exact h.joint e x
    · exact zero_le_one
  obtain ⟨a,ha⟩ := Rounding.rationalize
  have hz : ∀ᶠ k in atTop, ∀ i, 0 ≤ a k (s i) := by
    apply eventually_all.mpr
    intro i
    rcases (hs i).eq_or_lt with he|he
    · simp [← he]
    exact ((ha (s i)).eventually_const_lt he).mono fun k hk => Rat.cast_nonneg.mp hk.le
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hz.and ((ha 1).eventually_const_lt zero_lt_one))
  let j (k : ℕ) := K+k
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k K) tendsto_id
  choose d f hd hf using fun k => Rounding.clear_denoms _ (hK (j k) (Nat.le_add_right K k)).1
  let n k i := f k i * (k+1)
  let D (k : ℕ) := (d k:ℝ) * ((k:ℝ)+1)
  have hn k i : (n k i:ℝ) = (a (j k) (s i):ℝ) * D k := by
    simp only [n,Nat.cast_mul,Nat.cast_add,Nat.cast_one,hf,D,mul_assoc]
  have hp k : k+1 ≤ n k o := by
    have ht : 0 < (f k o:ℝ) := by
      rw [hf]
      exact mul_pos (hK _ (Nat.le_add_right K k)).2 (by exact_mod_cast hd k)
    exact Nat.le_mul_of_pos_left _ (by exact_mod_cast ht)
  have ht i : Tendsto (fun k => (n k i:ℝ) / n k o) atTop (𝓝 (s i)) := by
    have hD k : D k ≠ 0 := by have := hd k; unfold D; positivity
    simp only [hn,mul_div_mul_right _ _ (hD _)]
    simpa only [div_one,Function.comp_def,Pi.div_apply,show s o = 1 from rfl] using
      (((ha (s i)).div (ha 1) one_ne_zero).comp hj)
  refine ⟨fun k => n k o,fun k i x => n k (.inl (i,x)),fun k e x => n k (.inr (.inl (e,x))),
    tendsto_atTop_mono (fun k => le_trans (Nat.le_succ k) (hp k)) tendsto_id,
    fun k => lt_of_lt_of_le (Nat.succ_pos k) (hp k),?_,fun i x => ht (.inl (i,x)),
    fun e x => ht (.inr (.inl (e,x)))⟩
  intro k
  constructor
  · intro i
    apply Nat.cast_injective (R:=ℝ)
    simp only [Nat.cast_sum,hn,s,Sum.elim_inl,Sum.elim_inr,Function.uncurry,o,
      ← sum_mul,← Rat.cast_sum,← map_sum,h.site]
  · intro e
    funext x
    apply Nat.cast_injective (R:=ℝ)
    simp only [rows,Nat.cast_sum,hn,s,Sum.elim_inl,Sum.elim_inr,Function.uncurry,
      ← sum_mul,← Rat.cast_sum,← map_sum,h.left]
  · intro e
    funext x
    apply Nat.cast_injective (R:=ℝ)
    simp only [cols,Nat.cast_sum,hn,s,Sum.elim_inl,Sum.elim_inr,Function.uncurry,
      ← sum_mul,← Rat.cast_sum,← map_sum,h.right]
end
end Bethe.PaletteCount

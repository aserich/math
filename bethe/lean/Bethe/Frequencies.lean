module
public import Bethe.Excess

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


namespace Rounding
open Module

/-- Rationalize real frequencies while retaining all rational
linear identities. Only finitely many coordinates are used at a time. -/
theorem rationalize :
    ∃ a : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x, Tendsto (fun n => (a n x:ℝ)) atTop (𝓝 x) := by
  let B := Basis.ofVectorSpace ℚ ℝ
  have ha (x : ℝ) : ∃ v : ℕ → ℚ, Tendsto (fun n => (v n:ℝ)) atTop (𝓝 x) := by
    obtain ⟨z,hz,h⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
    choose v hv using hz
    exact ⟨v,by simpa only [hv]⟩
  choose v hv using ha
  let a n := B.constr ℚ (fun i => v (B i) n)
  refine ⟨a,fun x => ?_⟩
  let w := B.repr x
  have he : ∑ i ∈ w.support, w i • B i = x := by
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,w] using B.linearCombination_repr x
  rw [← he]
  simp only [map_sum,map_smul,a,Basis.constr_basis]
  simp only [Rat.cast_sum,Rat.smul_def,Rat.cast_mul,Rat.cast_id]
  exact tendsto_finsetSum _ fun i _ => (hv (B i)).const_mul _

variable {I : Type} [Fintype I]

theorem clear_denoms (z : I → ℚ) (hz : ∀ i, 0 ≤ z i) :
    ∃ (d : ℕ) (n : I → ℕ), 0 < d ∧ ∀ i, (n i:ℝ) = (z i:ℝ) * d := by
  let d := ∏ i, (z i).den
  refine ⟨d,fun i => (z i).num.toNat * (d / (z i).den),prod_pos (fun i _ => Rat.den_pos _),?_⟩
  intro i
  have hd : (z i).den ∣ d := dvd_prod_of_mem _ (mem_univ i)
  have he : ((z i).num.toNat:ℝ) = ((z i).num:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hz i))
  have hn := congrArg (Rat.cast (K:=ℝ)) (Rat.mul_den_eq_num (z i))
  push_cast at hn
  rw [Nat.cast_mul,he,← hn,Nat.cast_div_charZero hd]
  have hp : (0:ℝ) < (z i).den := by exact_mod_cast Rat.den_pos _
  field_simp

def Preserves (p : I → ℝ) (n : I → ℕ) :=
  ∀ f g : I → ℕ, (∑ i, p i * f i) = (∑ i, p i * g i) →
    (∑ i, n i * f i) = (∑ i, n i * g i)

theorem preserve (p : I → ℝ) (a : ℝ →ₗ[ℚ] ℚ) {n : I → ℕ} {d : ℕ}
    (hn : ∀ i, (n i:ℝ) = (a (p i):ℝ)*d) : Preserves p n := by
  intro f g h
  have he (f : I → ℕ) : ((∑ i, n i * f i : ℕ):ℝ) = (a (∑ i, p i*f i):ℝ)*d := by
    have hg i : a (p i * f i) = (f i:ℚ)*a (p i) := by
      rw [mul_comm,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
    simp only [Nat.cast_sum,Nat.cast_mul,hn,map_sum,hg,Rat.cast_sum,Rat.cast_mul,
      Rat.cast_natCast,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  exact Nat.cast_injective (R:=ℝ) (by rw [he,he,h])

theorem counts (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : I → ℕ, 0 < ∑ i, n i ∧ Preserves p n ∧
      ∑ i, |(n i:ℝ)/(∑ j, (n j:ℝ)) - p i| < δ := by
  obtain ⟨a,ha⟩ := rationalize
  let z k i := (a k (p i):ℝ)
  let Z k := ∑ i, z k i
  have hZ : Tendsto Z atTop (𝓝 1) := hs ▸ tendsto_finsetSum univ (fun i _ => ha (p i))
  have hd' : Tendsto (fun k => ∑ i, |z k i/Z k - p i|) atTop (𝓝 0) := by
    simpa only [div_one,sub_self,abs_zero,sum_const_zero,z,Pi.div_apply] using
      tendsto_finsetSum (univ : Finset I) (fun i _ => (((ha (p i)).div hZ one_ne_zero).sub_const (p i)).abs)
  have hz : ∀ᶠ k in atTop, ∀ i, 0 ≤ a k (p i) := by
    apply eventually_all.mpr
    intro i
    rcases (hp i).eq_or_lt with he|he
    · simp [← he]
    exact ((ha (p i)).eventually_const_lt he).mono fun k hk => Rat.cast_nonneg.mp hk.le
  obtain ⟨k,⟨hk,hp'⟩,hl⟩ := ((hz.and (hZ.eventually_const_lt zero_lt_one)).and
    (hd'.eventually_lt_const hd)).exists
  obtain ⟨d,n,h₁,h₂⟩ := clear_denoms _ hk
  have he : (∑ i, (n i:ℝ)) = Z k * d := by simp only [Z,z,h₂,sum_mul]
  have hn : (0:ℝ) < ∑ i, (n i:ℝ) := by rw [he];positivity
  refine ⟨n,by exact_mod_cast hn,preserve p (a k) h₂,?_⟩
  have hd'' : (d:ℝ) ≠ 0 := by positivity
  rw [he]
  simp only [h₂,mul_div_mul_right _ _ hd'']
  exact hl

end Rounding
end
end Bethe

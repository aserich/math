module
public import OddSpin.MarkedAncestors

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Replacing a compound field on a prescribed replica tree
Subtract each quadratic observable from that of the original mark.
On two marked indices the discrepancy is governed by the pair profile.
All constants in this intermediate estimate may depend on the mesh. -/
open Set OneStep Moment
variable {n k : ℕ} {a : ℝ} {ms : List ℝ} {T : Shape} {w : ℝ → ℝ}

def traceCost (k n : ℕ) := (2^(k+2):ℝ)*128*n^2+2*n

lemma Builds.residual (ho : ordered ms) {ha : Tiny a} {x : Hier (0::ms)}
    (hb : Builds ha (0::ms) n x w) (u : Roots ms) (hu : extend u (Kernel.unit (0::ms))=u)
    (k : ℕ) (hk : 0<k) (y : Mark ms) :
    ∃ F : Observable, Known (mesh ms) F ∧
      (∀ T, Good k T →
        |moment (posterior (extend u x)) sign k T - moment (posterior u) sign k T -
          a^2*(quadratic (posterior u) y k T-coef F 2 k ∅ T)| ≤ n*(2^k*8192*a^4)) ∧
      ∀ l A, smallSet l A → A.card=2 → ∀ T, Good l T →
        |F l A T - obs (posterior u) sign (old k sign) l A T *
          (twice y (splitPair A T)-w (splitPair A T))| ≤ traceCost k n*a^2 := by
  induction hb with
  | start =>
    refine ⟨mixed (posterior u) sign y sign k,obs_known _ _ _,?_,?_⟩
    · intro T ht
      rw [hu]; simp [quadratic]
    intro l A hs hi T ht
    rw [mixed_at ho _ _ k hs hi ht]
    simp [traceCost]
  | @next n x z w prev v r hv hp hn hz ih =>
    obtain ⟨F,hF,h₁,h₂⟩ := ih
    let V := posterior (extend u x)
    refine ⟨fun l A T => F l A T - mixed V sign v sign k l A T,hF.sub (obs_known _ _ _),?_,?_⟩
    · intro T ht
      rw [show extend u (fuse (0::ms) x z) = extend (extend u x) (packet ha v) from
        by rw [packet_eq ha v z hp hn]; exact (fuse_assoc ..).symm,
        posterior_add _ _ _ hk ht.1,coef_sub (G:=mixed V sign v sign k) hF (obs_known _ _ _) (show smallSet k ∅ by simp [smallSet])]
      have he := local_error V v (levels_of_ordered ho) ha hk ht
      rw [localChange,div_sub' (by exact pow_ne_zero 2 ha.1.ne'),abs_div,
        abs_of_nonneg (sq_nonneg a),div_le_iff₀ (by exact pow_pos ha.1 2)] at he
      have hh := h₁ T ht
      change |moment V sign k T + addMark V sign v sign a k T - _ -
        a^2*(_-(coef F 2 k ∅ T - quadratic V v k T))| ≤ _
      change |moment V sign k T - _ - _| ≤ _ at hh
      push_cast
      rw [abs_le] at he hh ⊢
      constructor <;> linarith
    intro l A hs hi T ht
    dsimp only
    rw [mixed_at ho (posterior (extend u x)) v k hs hi ht]
    have h₃ := h₂ l A hs hi T ht
    have h₄ := prev.old_error ho u hu k hi ht
    have h₅ := hz _ (splitPair_mem hs hi ht)
    let t := splitPair A T
    let X := obs (posterior u) sign (old k sign) l A T
    let Y := obs V sign (old k sign) l A T
    have hx : |X| ≤ 1 := obs_le _ signs (old_le signs _) _ _ _
    have ht' : |twice v t| ≤ 1 := moment_bd _ signs _ _
    have h₆ : |(Y-X) * twice v t| ≤ n*(2^(k+2)*128*a^2) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht').trans h₄
    have h₇ : |X * (twice v t - r t)| ≤ 2*a^2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h₅
    change |F l A T - X * (twice y t - w t)| ≤ _ at h₃
    change |F l A T - Y * twice v t - X * (twice y t - (r t+w t))| ≤ _
    unfold traceCost at *
    push_cast
    rw [abs_le] at h₃ h₆ h₇ ⊢
    have hh : 0 ≤ (2:ℝ)^(k+2)*128*(n+1)*a^2 := by positivity
    constructor <;> linarith only [h₃,h₆,h₇,hh]



def responseCost (k n : ℕ) := (n+1)*(2^k*8192:ℝ) + cap 2 k 0 * traceCost k n

theorem Rises.one_response (s : Rises (0::ms)) (ho : ordered ms)
    (y : Mark ms) (he : ∀ t ∈ Ico (0:ℝ) 1, pair (vec y) t = s.up t)
    (hk : 0<k) (ht : Good k T)
    (ha : Tiny a) (u : Roots ms) (hu : extend u (Kernel.unit (0::ms))=u) :
    |moment (posterior (extend u (s.chain a 1 0 0))) sign k T -
      moment (posterior (extend u (packet ha y))) sign k T| ≤
      responseCost k (0::ms).length*a^4 := by
  let n := (0::ms).length
  obtain ⟨F,_,h₁,h₂⟩ :=
    (s.builds ha (levels_of_ordered ho)).residual ho u hu k hk y
  have hh := h₁ T ht
  have ht' : 0 ≤ traceCost k n * a^2 := by unfold traceCost; positivity
  have h₃ : |coef F 2 k ∅ T| ≤ cap 2 k 0 * (traceCost k n * a^2) := by
    refine each_bound ht' ?_ (by simp [smallSet]) ht
    intro l A hs hi U hU
    simp only [Finset.card_empty,Nat.zero_add] at hi
    have hu := h₂ l A hs hi U hU
    have hh' : twice y (splitPair A U) = s.up (splitPair A U) :=
      he _ (splitPair_mem hs hi hU)
    simpa only [hh',sub_self,mul_zero,sub_zero] using hu
  have h₄ := local_error (posterior u) y (levels_of_ordered ho) ha hk ht
  rw [localChange,div_sub' (by exact pow_ne_zero 2 ha.1.ne'),abs_div,
    abs_of_nonneg (sq_nonneg a),div_le_iff₀ (by exact pow_pos ha.1 2)] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg a)
  rw [←abs_of_nonneg (sq_nonneg a),←abs_mul,abs_of_nonneg (sq_nonneg a)] at h₅
  rw [posterior_add _ _ _ hk ht.1,responseCost]
  unfold n at *
  rw [abs_le] at hh h₄ h₅ ⊢
  constructor <;> linarith

end
end OddSpin.Layer

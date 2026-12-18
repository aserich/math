module
public import OnePool.DegreeLaw

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Scheme
variable {A R : Type} [Fintype A] [Fintype R]
variable (P : Scheme A R) (L : A → Rate Bool)

/-- Choose a variable, with one of its half-edges distinguished.
The probability is proportional to the node weight, per choice of edge. -/
def hole : Selection.Dist (Σ a, Fin (P.v a)) :=
  ⟨fun u => P.α u.1 / P.mean,fun _ => div_nonneg (P.α.nn _) P.mean_pos.le,by
    rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,← sum_div]
    convert div_self P.mean_pos.ne' using 2
    exact sum_congr rfl fun _ _ => mul_comm _ _⟩

theorem hole_mean (f : A → ℕ → ℝ) :
    P.mean * P.hole.E (fun u => f u.1 u.2) =
      P.α.E (fun a => ∑ i ∈ range (P.v a), f a i) := by
  rw [Selection.Dist.E,Fintype.sum_sigma,mul_sum,Selection.Dist.E]
  apply sum_congr rfl
  intro a _
  rw [← Fin.sum_univ_eq_sum_range, mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change P.mean * (P.α a / P.mean * f a i) = _
  rw [← mul_assoc, mul_div_cancel₀ _ P.mean_pos.ne']

def mix (x y : Belief) (a : A) (d i : ℕ) :=
  L a ⋆ₛ copies (P.feed y) i ⋆ₛ copies (P.feed x) (d-i)

def hybrid (x y : Belief) := lawSum fair P.hole
  fun u => out fair (P.mix L x y u.1 (P.v u.1 - 1) u.2)

theorem hybrid_diag (x : Belief) : P.hybrid L x x = P.B L x := by
  apply av_ext
  intro f hf
  rw [hybrid,B,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf]
  apply mul_left_cancel₀ P.mean_pos.ne'
  rw [P.hole_mean (fun a i => av (out fair (P.mix L x x a (P.v a-1) i)) f),
      P.size_biased]
  refine P.α.eq fun a => ?_
  calc
    _ = ∑ _ ∈ range (P.v a), av (out fair (P.openSite L x a)) f := by
      refine sum_congr rfl fun i hi => ?_
      have he := mem_range.mp hi
      rw [mix,← copies_add,Nat.add_sub_of_le (by omega)]
      rfl
    _ = _ := by simp

theorem hybrid_ct (hL : ∀ a, Chan (L a) 2) :
    Continuous fun q : Belief × Belief => P.hybrid L q.1 q.2 := by
  apply lawSum_ct
  rintro ⟨a,i⟩
  let G := fun q : Belief × Belief => P.mix L q.1 q.2 a (P.v a-1) i
  have hv : Varies G :=
    both_var (G:=fun _ => L a)
      (H:=fun q : Belief × Belief => copies (P.feed q.2) i ⋆ₛ
        copies (P.feed q.1) (P.v a-1-i))
      (hL a).fixed (both_var (G:=fun q => copies (P.feed q.2) i)
        (H:=fun q => copies (P.feed q.1) (P.v a-1-i))
        (fun h => P.feeds_var i (continuous_snd.comp h))
        (fun h => P.feeds_var _ (continuous_fst.comp h)))
  exact varying_out (G:=G) hv
    (fun q => (hL a).both ((P.repeats q.2 _).both (P.repeats q.1 _))) continuous_const

theorem replace_one (hL : ∀ a, Chan (L a) 2) (x y : Belief) (a : A)
    {d i : ℕ} (hi : i < d) :
    gain (P.mix L x y a d (i+1)) fair - gain (P.mix L x y a d i) fair =
      let p := out fair (P.mix L x y a (d-1) i)
      av p (gain (P.feed y)) - av p (gain (P.feed x)) := by
  let V := P.mix L x y a (d-1) i
  have hc : Chan V (2 * (2^i * 2^(d-1-i))) :=
    (hL _).both ((P.repeats _ _).both (P.repeats _ _))
  have old : P.mix L x y a d i = V ⋆ₛ P.feed x := by
    unfold V mix
    rw [show d-i = d-1-i+1 by omega,copies_succ, together_assoc,together_assoc]
  have new : Same (P.mix L x y a d (i+1)) (V ⋆ₛ P.feed y) := by
    unfold V mix
    rw [show d-(i+1) = d-1-i by omega,copies_succ, together_assoc (L a),
      together_assoc (copies _ i), together_assoc (copies _ i)]
    exact same_left _ (same_left _ ((P.feed_chan _).flip (P.repeats _ _)))
  rw [same_gain new, old,hc.chain (P.feed_chan _),hc.chain (P.feed_chan _),add_sub_add_left_eq_sub]


theorem energy_diff (hL : ∀ a, Chan (L a) 2) (x y : Belief) :
    P.energy L y - P.energy L x = P.mean * P.ρ.E (fun r =>
      kernel (P.j r) y (P.hybrid L x y) - kernel (P.j r) x (P.hybrid L x y)) := by
  have ha (p : Belief) : Continuous (gain (P.feed p)) :=
    varying_gain (G:=fun _ => P.feed p) (P.feed_chan p).fixed continuous_id
  rw [P.ρ.sub,← P.feed_gain,← P.feed_gain,hybrid,lawSum_av _ _ _ (ha _),
    lawSum_av _ _ _ (ha _),← P.hole.sub]
  rw [P.hole_mean (fun a i => av (out fair (P.mix L x y a (P.v a-1) i)) (gain (P.feed y)) -
      av (out fair (P.mix L x y a (P.v a-1) i)) (gain (P.feed x))),
    energy,energy,← P.α.sub]
  apply P.α.eq
  intro a
  calc
    _ = ∑ i ∈ range (P.v a), (gain (P.mix L x y a (P.v a) (i+1)) fair -
        gain (P.mix L x y a (P.v a) i) fair) := by
      rw [sum_range_sub (fun i => gain (P.mix L x y a (P.v a) i) fair)]
      simp [root,mix]
    _ = _ := sum_congr rfl fun _ hi => P.replace_one L hL x y a (mem_range.mp hi)

theorem J_diff (hL : ∀ a, Chan (L a) 2) (x y : Belief) :
    P.J L y - P.J L x = P.mean * P.ρ.E (fun r =>
      (kernel (P.j r) y (P.hybrid L x y) - kernel (P.j r) x (P.hybrid L x y)) -
      P.j r / (P.j r + 1:ℝ) * (checkCost (P.j r+1) y - checkCost (P.j r+1) x)) := by
  rw [J,J,sub_sub_sub_comm,P.energy_diff L hL,tax,tax,← mul_sub,← mul_sub,← P.ρ.sub,← P.ρ.sub]
  simp only [mul_sub]

end Scheme
end Codes.Density

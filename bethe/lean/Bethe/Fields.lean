module
public import Bethe.Clusters

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e : G.E} {v u : G.V}
  {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}

def bump (b : G.V → ℝ) (v : G.V) (t : ℝ) (i : G.V) := b i + if v = i then t else 0

theorem bump_nn (hb : 0 ≤ b) (v : G.V) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bump b v t :=
  fun i => add_nonneg (hb i) (by split <;> first | exact ht | exact le_rfl)

theorem bump_sum (b : G.V → ℝ) (v : G.V) (t : ℝ) (S : Finset G.V) :
    ∑ i ∈ S, bump b v t i = (∑ i ∈ S, b i) + if v ∈ S then t else 0 := by
  simp [bump,sum_add_distrib]

theorem bump_clusters (b : G.V → ℝ) (v : G.V) (t c : ℝ) (A : Finset G.E) :
    G.clusters c (bump b v t) A * (exp (∑ i ∈ G.comp A v, b i) + c) =
    G.clusters c b A * (exp (∑ i ∈ G.comp A v, b i) * exp t + c) := by
  let d (b : G.V → ℝ) (S : Finset G.V) := exp (∑ i ∈ S, b i) + c
  have he : ∏ S ∈ (G.comps A).erase (G.comp A v), d (bump b v t) S =
      ∏ S ∈ (G.comps A).erase (G.comp A v), d b S := by
    apply prod_congr rfl
    intro S hS
    obtain ⟨h,g⟩ := mem_erase.mp hS
    have hn : v ∉ S := fun hv => h ((mem_block g).mp hv).symm
    simp [d,bump_sum,hn]
  have h : d (bump b v t) (G.comp A v) = exp (∑ i ∈ G.comp A v, b i) * exp t + c := by
    simp [d,bump_sum,conn.refl,exp_add]
  change (∏ S ∈ G.comps A, d (bump b v t) S) * d b (G.comp A v) = (∏ S ∈ G.comps A, d b S) * _
  rw [← prod_erase_mul _ (d (bump b v t)) (comp_mem A v),he,h,mul_right_comm,
      prod_erase_mul _ _ (comp_mem A v)]

variable {x y r : ℝ}

theorem spin_shift_identity (hc : 0 < c) (hr : 0 ≤ r) (hx : UnitProb x) (t : ℝ) :
    (exp t * exp (shift c r x) + c) * minus c r x =
    M c r (spin c t) x * (exp t+c) := by
  rw [add_mul,mul_assoc,mul_comm (exp (shift _ _ _)),shift_mul hc hr hx,Channel.split,add_mul,
    mul_right_comm (spin _ _),spin_up hc,mul_right_comm (1-spin _ _),spin_down hc]

theorem spin_shift (hc : 0 < c) (hr : 0 ≤ r) (hx : UnitProb x) (t : ℝ) :
    spin c (t+shift c r x) * M c r (spin c t) x = spin c t * plus r x := by
  have he := spin_shift_identity hc hr hx t
  apply mul_right_cancel₀ (show exp t+c ≠ 0 by positivity)
  rw [mul_assoc,← he,← mul_assoc,← exp_add,spin_up hc,exp_add,
    mul_assoc,mul_comm (exp (shift _ _ _)),shift_mul hc hr hx,mul_right_comm,spin_up hc]

theorem bump_weight (hc : 0 < c) (hr : 0 ≤ r) (hx : UnitProb x) (b : G.V → ℝ) (w : G.E → ℝ)
    (A : Finset G.E) (v : G.V) :
    G.weight c (bump b v (shift c r x)) w A * minus c r x =
    G.weight c b w A * M c r (G.color c b A v) x := by
  rw [weight,weight,mul_assoc,mul_assoc]
  apply congrArg
  apply mul_right_cancel₀ (show exp (∑ i ∈ G.comp A v,b i)+c ≠ 0 by positivity)
  rw [mul_right_comm,bump_clusters,mul_assoc,mul_assoc,spin_shift_identity hc hr hx]
  rfl

theorem same_shift (c r x y t z : ℝ) (he : z*M c r t y = t*plus r y) :
    M c r t y * M c r z x = M c r t y * M c r t x +
      r^2 * Channel.slope c x * Channel.slope c y * (t*(1-t)) := by
  have ha (v : ℝ) : plus r v = minus c r v + r*Channel.slope c v := by
    unfold plus minus Channel.slope; ring
  have hb (v u : ℝ) : M c r u v = minus c r v + u*r*Channel.slope c v := by
    rw [Channel.split,ha]; ring
  have hp : M c r t y * (z-t) = r*Channel.slope c y*(t*(1-t)) := by
    rw [mul_sub,mul_comm _ z,he,hb,ha]; ring
  rw [hb x z,hb x t]
  linear_combination r * Channel.slope c x * hp

def fields (b : G.V → ℝ) (e : G.E) (c r x y : ℝ) :=
  bump (bump b (G.left e) (shift c r y)) (G.right e) (shift c r x)

theorem fields_nn (hc : 0 < c) (hb : 0 ≤ b) (hr : 0 ≤ r) (hx : Allowed c x)
    (hy : Allowed c y) (e : G.E) : 0 ≤ fields b e c r x y :=
  bump_nn (bump_nn hb _ (shift_nn hc hr hy)) _ (shift_nn hc hr hx)

theorem fields_weight (hc : 0 < c) (hr : 0 ≤ r) (hx : Allowed c x) (hy : Allowed c y)
    (b : G.V → ℝ) (w : G.E → ℝ) (A : Finset G.E) (e : G.E) :
    G.weight c (fields b e c r x y) w A * (minus c r x * minus c r y) =
    G.weight c b w A * (M c r (G.color c b A (G.left e)) y * M c r x (G.color c b A (G.right e)) +
      if G.conn A (G.left e) (G.right e) then r^2 * Channel.slope c x * Channel.slope c y *
        (G.color c b A (G.left e) * (1-G.color c b A (G.left e))) else 0) := by
  rw [fields,← mul_assoc,bump_weight hc hr (hx.unit hc),mul_right_comm,
    bump_weight hc hr (hy.unit hc),mul_assoc,Channel.symm c r x]
  apply congrArg
  by_cases h : G.conn A (G.left e) (G.right e)
  · rw [ite_eq_left h,show G.color c b A (G.right e) = G.color c b A (G.left e)
      by unfold color; rw [h.comp_eq]]
    apply same_shift
    unfold color
    rw [bump_sum,ite_eq_left (mem_comp.mpr h.symm),← h.comp_eq]
    exact spin_shift hc hr (hy.unit hc) _
  rw [ite_eq_right h,add_zero]
  unfold color
  rw [bump_sum,ite_eq_right (show G.left e ∉ G.comp A (G.right e) from
    fun p => h (mem_comp.mp p).symm),add_zero]

end
end Bethe.Graph

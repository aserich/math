module
public import Bethe.Association
public import Bethe.Fields
public import Bethe.EdgeBounds

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e : G.E} {v u : G.V}
  {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}

variable {x y p t : ℝ}

def gap (c r x y u v : ℝ) := r*(1+c+r)/c*((u-x)*(v-y))

theorem increment (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (hx : Allowed c x) (hy : Allowed c y)
    (A : Finset G.E) (e : G.E) :
    G.weight c (fields b e c (w e) x y) w A * (minus c (w e) x * minus c (w e) y) +
      G.weight c b w A * gap c (w e) x y (G.color c b A (G.left e)) (G.color c b A (G.right e)) ≤
    G.weight c b w A * (1+w e*G.ratio c b A e) * M c (w e) x y := by
  rw [fields_weight hc (hw e) hx hy,← mul_add,mul_assoc (G.weight c b w A)]
  apply mul_le_mul_of_nonneg_left _ (weight_nn hc b hw A)
  have he := Channel.det hc (w e) (G.color c b A (G.left e)) (G.color c b A (G.right e)) x y
  unfold gap ratio
  by_cases h : G.conn A (G.left e) (G.right e)
  · have hs := Channel.shared hc (hw e) hx hy (color_allowed hc hb A (G.left e))
    have hz : G.color c b A (G.right e) = G.color c b A (G.left e) := by unfold color;rw [h.comp_eq]
    rw [ite_eq_left h,ite_eq_left h,mul_one,hz]
    rw [hz] at he
    linarith only [he,hs]
  rw [ite_eq_right h,ite_eq_right h,add_zero,← M]
  linarith only [he]

def marginal (hc : 0 < c) (b : G.V → ℝ) (hw : 0 ≤ w) (F : Finset G.E) (v : G.V) :=
  (fk hc b hw F).E (fun A => G.color c b A v)

theorem marginal_allowed (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (F : Finset G.E) (v : G.V) :
    Allowed c (marginal hc b hw F v) :=
  (fk hc b hw F).bounds (fun A => color_allowed hc hb A v)

theorem fields_comparison (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (he : e ∉ F)
    (hx : Allowed c x) (hy : Allowed c y)
    (h : 0 ≤ (marginal hc b hw F (G.left e)-x)*(marginal hc b hw F (G.right e)-y)) :
    G.Zsub c (fields b e c (w e) x y) w F * (minus c (w e) x * minus c (w e) y) ≤
    G.Zsub c b w (insert e F) * M c (w e) x y := by
  have hn := h.trans (colors_fkg hc hb hw F (G.left e) (G.right e) x y)
  have hr : 0 ≤ (fk hc b hw F).E (fun A => gap c (w e) x y
      (G.color c b A (G.left e)) (G.color c b A (G.right e))) := by
    unfold gap
    rw [Dist.left]
    have hp : 0 ≤ w e := hw e
    exact mul_nonneg (by positivity) hn
  have ha := mul_nonneg hr (Zsub_pos hc b hw F).le
  rw [fk_E] at ha
  apply le_trans (le_add_of_nonneg_right ha)
  rw [Zsub_insert hc b w he,Zsub,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
  exact sum_le_sum (fun A _ => increment hc hb hw hx hy A e)

theorem insertion (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (he : e ∉ F)
    (hp : Allowed c p) (ht : Allowed c t) :
    ∃ x y, Allowed c x ∧ Allowed c y ∧
      log (G.Zsub c (fields b e c (w e) x y) w F) - p*shift c (w e) y -
      t*shift c (w e) x + L c (w e) p t ≤ log (G.Zsub c b w (insert e F)) := by
  obtain ⟨x,y,hx,hy,hm,h1,h2⟩ := marginal_choice hc (hw e) hp (marginal_allowed hc hb hw F (G.right e))
  have h3 : 0 ≤ (marginal hc b hw F (G.left e)-x)*(marginal hc b hw F (G.right e)-y) := by
    rcases h2 with rfl|rfl
    · exact mul_nonneg (sub_nonneg.mpr (marginal_allowed hc hb hw F _).1) (sub_nonneg.mpr h1)
    simp
  have ha := minus_pos hc (hw e) (hx.unit hc)
  have hd := minus_pos hc (hw e) (hy.unit hc)
  have hi := fields_comparison hc hb hw he hx hy h3
  have hl := log_le_log (mul_pos (Zsub_pos hc _ hw F) (mul_pos ha hd)) hi
  rw [log_mul (Zsub_pos hc _ hw _).ne' (mul_pos ha hd).ne',log_mul ha.ne' hd.ne',
    log_mul (Zsub_pos hc b hw _).ne' (Channel.pos hc (hw e) (hx.unit hc) (hy.unit hc)).ne'] at hl
  refine ⟨x,y,hx,hy,?_⟩
  linarith only [hl,Channel.support hc (hw e) (hx.unit hc) (hy.unit hc) (hp.unit hc) (ht.unit hc) hm]

end
end Bethe.Graph

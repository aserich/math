module
public import Bethe.Dual

@[expose] public section
namespace Bethe
noncomputable section
open Real Finset Channel
open scoped Classical

variable {x y c w : ℝ} {ρ : Dist (Bool × Bool)}

theorem average_W (c w x y : ℝ) :
    ∑ z : Bool × Bool, mass x z.1 * mass y z.2 * W c w z = M c w x y := by
  rw [Fintype.sum_prod_type]
  simp [W,M,same]
  ring

theorem product_support (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y)
    (hr : Coupled x y ρ) : edgeTerm c w x y ρ ≤ log (M c w x y) := by
  let m := M c w x y
  have hm : 0 < m := Channel.pos hc hw hx hy
  have hs : ∑ z, Dual.ref c w x y m (fun _ => m) (fun _ => m) z = 1 := by
    have he (z : Bool × Bool) : Dual.ref c w x y m (fun _ => m) (fun _ => m) z =
        mass x z.1 * mass y z.2 * W c w z / m := by unfold Dual.ref;field_simp
    simp_rw [he]
    rw [← Finset.sum_div,average_W]
    exact div_self hm.ne'
  refine (Dual.bound hc hw hm (fun _ => hm) (fun _ => hm) hr hx hy hs).trans_eq ?_
  unfold Dual.objective mean m
  ring

theorem values_bdd (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    BddAbove (edgeValues c w x y) := by
  refine ⟨log (M c w x y),?_⟩
  rintro _ ⟨_,h,rfl⟩
  exact product_support hc hw hx hy h

theorem edge_le (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y)
    (hr : Coupled x y ρ) : edgeTerm c w x y ρ ≤ L c w x y :=
  le_csSup (values_bdd hc hw hx hy) ⟨ρ,hr,rfl⟩

theorem L_le (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    L c w x y ≤ log (M c w x y) := csSup_le (values_ne c w hx hy) (by
  rintro _ ⟨_,h,rfl⟩
  exact product_support hc hw hx hy h)

theorem H_indep (hx : UnitProb x) (hy : UnitProb y) :
    ((coin x hx).prod (coin y hy)).H = h x + h y := by
  let r := (coin x hx).prod (coin y hy)
  have hr : Coupled x y r := independent hx hy
  have he (z : Bool × Bool) (hz : 0 < r z) :
      -log (r z) = -log (mass x z.1) + -log (mass y z.2) := by
    change -log (mass x z.1 * mass y z.2) = _
    rw [log_mul (hr.left_support z hz).ne' (hr.right_support z hz).ne',neg_add]
  change r.H = _
  rw [r.H_eq,r.support_eq he,Dist.add,hr.left (fun a => -log (mass x a)),
    hr.right (fun a => -log (mass y a)),h_eq,h_eq]

theorem L_nonneg (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    0 ≤ L c w x y := by
  refine le_trans ?_ (edge_le hc hw hx hy (independent hx hy))
  rw [edgeTerm,H_indep]
  have hn (z : Bool × Bool) : 0 ≤ log (W c w z) := by
    apply log_nonneg
    unfold W; split_ifs <;> first | exact le_rfl | exact le_add_of_nonneg_right (by positivity)
  linarith only [((coin x hx).prod (coin y hy)).nonneg hn]

theorem K_le (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    K c w x y ≤ log (M c w x y / (1+w)) := by
  rw [K,log_div (Channel.pos hc hw hx hy).ne' (by positivity)]
  exact sub_le_sub (L_le hc hw hx hy) le_rfl

theorem K_bounds (hc : 0 < c) (hw : 0 ≤ w) (hx : Allowed c x) (hy : Allowed c y) :
    K c w x y ∈ Set.Icc (-log (1+w)) (0:ℝ) := by
  constructor
  · unfold K; linarith only [L_nonneg hc hw (hx.unit hc) (hy.unit hc)]
  unfold K
  refine sub_nonpos.mpr ((L_le hc hw (hx.unit hc) (hy.unit hc)).trans
    (log_le_log (Channel.pos hc hw (hx.unit hc) (hy.unit hc)) ?_))
  exact add_le_add le_rfl (mul_le_of_le_one_right hw ((same_le hc (hx.unit hc) hy).trans hy.2))

theorem K_one (hc : 0 < c) (hw : 0 ≤ w) : K c w 1 1 = 0 := by
  have h1 := one_allowed hc
  have ha := h1.unit hc
  refine le_antisymm (K_bounds hc hw h1 h1).2 ?_
  have hh := edge_le hc hw ha ha (independent ha ha)
  have he : ((coin 1 ha).prod (coin 1 ha)).E (fun z => log (W c w z)) = log (1+w) := by
    rw [Dist.prod_E]; simp [Dist.E,coin,W]
  rw [edgeTerm,he,H_indep] at hh
  unfold K; linarith

end
end Bethe

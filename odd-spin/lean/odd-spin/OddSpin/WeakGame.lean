module
public import OddSpin.TailBound

@[expose] public section
open MeasureTheory Filter Topology Set
namespace OddSpin.Moment
noncomputable section
open Heat Clock

/-! # Quantitative transfer to a game in the weak-clause scaling
All interaction terms are in the rescaled inner product. In particular the
polynomial correction enters with a minus sign. -/

variable {H : Space} {x y z w : Box H} {S : Box H → ℝ} {k : ℕ} {a c d C L : ℝ}
  {D : Set (Box H)} {τ : Warp → Box H → Box H}

def game (k : ℕ) (c a : ℝ) (S : Box H → ℝ) (x y : Box H) :=
  S y + c/2 * dot a x y - c/(2*(k+1)) * dot a x (x^k)

def remSite (c : ℝ) (S : Box H → ℝ) (y : Box H) :=
  S y - (Heat.site c (law 1 c (pair y)) - c/2)

lemma residue_eq (hx : Cube x) (hy : Cube y) :
    residue k c (game k c a S) x y =
      remSite c S y + c/2 * rest a x y - c/(2*(k+1))*rest a x (x^k) := by
  have hi : Integrable (fun t => pair x t * pair y t) Replica.unit := (hx.prod hy).int 0
  have hj : Integrable (fun t => pair x t ^ (k+1)) Replica.unit := (hx.pow _).int 0
  have h : (∫ t, charge k c (pair x) (pair y) t ∂Replica.unit) =
      c * slotProd x y 0 - c/(k+1)*slotProd x (x^k) 0 := by
    simp only [charge,mul_assoc,integral_sub (hi.const_mul c) (hj.const_mul _),
      integral_const_mul]
    simp only [slotProd,axis,pair,Pi.pow_apply,pow_succ]
    congr 3
    ext t
    change x 0 t ^ k * x 0 t = x 0 t * x 0 t ^ k
    ring
  rw [residue,model,h,remSite,rest,rest,game]
  field_simp
  ring

structure SiteEst (D : Set (Box H)) (c a C : ℝ) (S : Box H → ℝ) : Prop where
  value : ∀ x ∈ D, |remSite c S x| ≤ C*a^2
  lip : ∀ x ∈ D, ∀ y ∈ D, |remSite c S x-remSite c S y| ≤
      C*a^2*(distAt x y 0+high x y)

def ShiftEst (D : Set (Box H)) (τ : Warp → Box H → Box H) (L : ℝ) : Prop :=
  ∀ W : Warp, ∀ d, W.small d → ∀ x ∈ D, distAt (τ W x) x 0 + high (τ W x) x ≤ L*d

def SupPlane (D : Set (Box H)) (c a : ℝ) (S : Box H → ℝ) (R : Box H → Box H) :=
  ∀ y ∈ D, ∀ z ∈ D, S z ≤ S y - c/2 * dot a (R y) (z-y)

lemma SiteEst.diag (ha : Small a) (hd : ∀ x ∈ D, Cube x) (hp : ∀ x ∈ D, x^k ∈ D)
    (hs : SiteEst D c a C S) :
    DiagonalBound D (game k c a S) k c ((C+3*|c/2|+3*|c/(2*(k+1))|)*a^2) := by
  intro x hx
  have h := hd _ hx
  change |game k c a S x (x^k) - Heat.cost _ _ _| ≤ _
  rw [← model_diag]
  change |residue k c (game k c a S) x (x^k)| ≤ _
  rw [residue_eq h (h.pow _)]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  have hb := rest_bound ha h (h.pow k)
  linarith only [hs.value _ (hp _ hx),mul_le_mul_of_nonneg_left hb (abs_nonneg (c/2)),
    mul_le_mul_of_nonneg_left hb (abs_nonneg (c/(2*(k+1))))]

lemma SiteEst.osc (ha : Small a) (hC : 0 ≤ C) (hd : Arena D τ)
    (hs : SiteEst D c a C S) (ht : ShiftEst D τ L) :
    Osc D τ k c (game k c a S)
      ((C+2*|c/2|+(k+1)*|c/(2*(k+1))|)*L*a^2) := by
  intro W d h x hx y hy
  have h₁ := hd.cube _ hx
  have h₂ := hd.cube _ hy
  have hu := hd.act.closed W _ hx
  have hv := hd.act.closed W _ hy
  have h₃ := hd.cube _ hu
  have h₄ := hd.cube _ hv
  have he : high (τ W x) x ≤ L*d :=
    (le_add_of_nonneg_left (dist_ge _ _ 0)).trans (ht _ _ h _ hx)
  have hf : high (τ W y) y ≤ L*d :=
    (le_add_of_nonneg_left (dist_ge _ _ 0)).trans (ht _ _ h _ hy)
  have h₅ := (hs.lip _ hv _ hy).trans (mul_le_mul_of_nonneg_left (ht _ _ h _ hy) (by positivity))
  have h₆ := (rest_lip ha h₃ h₁ h₄ h₂).trans
    (mul_le_mul_of_nonneg_left (add_le_add he hf) (sq_nonneg _))
  have h₇ := (rest_lip ha h₃ h₁ (h₃.pow k) (h₁.pow k)).trans
    (mul_le_mul_of_nonneg_left (add_le_add he ((high_power h₃ h₁ k).trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))) (sq_nonneg _))
  rw [residue_eq h₃ h₄,residue_eq h₁ h₂,sub_sub_sub_comm,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  linarith only [h₅,mul_le_mul_of_nonneg_left h₆ (abs_nonneg (c/2)),
    mul_le_mul_of_nonneg_left h₇ (abs_nonneg (c/(2*(k+1))))]

lemma game_point {R : Box H → Box H} (ha : Small a) (hd : ∀ x ∈ D, Cube x)
    (hs : SupPlane D c a S R) (hv : x ∈ D) (hz : x^k ∈ D)
    (hr : Cube (R (x^k))) (he : distAt x (R (x^k)) 0 ≤ C*a^2) (hy : y ∈ D) :
    game k c a S x y ≤ game k c a S x (x^k) + |c/2| *(2*C+6)*a^2 := by
  have h := hd _ hv
  have hi := hd _ hy
  have hj := hd _ hz
  have hh := hi.sub hj
  have hb := (rest_diff ha h hr hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (high_bound h hr) (sq_nonneg _)) (by norm_num))
  have hm := (slot_mul h hr hh 0).trans (mul_le_mul_of_nonneg_right he (by norm_num))
  have hk : |dot a (x-R (x^k)) (y-x^k)| ≤ (2*C+6)*a^2 := by
    rw [rest] at hb
    rw [← sub_add_cancel (dot _ _ _) (slotProd (x-R (x^k)) (y-x^k) 0)]
    exact (abs_add_le _ _).trans (by linarith only [hb,hm])
  have hn := (le_abs_self (c/2 * dot a (x-R (x^k)) (y-x^k))).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hk (abs_nonneg _)))
  rw [dot_sub ha.unit h hr hh,dot_comm a x,dot_sub ha.unit hi hj h,
    dot_comm a y x,dot_comm a (x^k) x] at hn
  unfold game
  linarith only [hn,hs _ hz _ hy]

end
end OddSpin.Moment

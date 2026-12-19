module

public import Capacity.Facet
public import Capacity.Shift

/-! The two incidence comparisons hold for the actual site and check
experiments of the code, for every joint finite channel. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] (P : Layout ι)

def weigh (f : ι → Bool → ℝ) : ℝ := ∑ i,16*(P.n i:ℝ)*∑ b,f i b
def U (y x : Messages ι) := P.weigh fun i b ↦ (y i b).gain fair (x i b)
def J (y : Messages ι) := P.weigh fun i b ↦ (y i b).info fair
def E (x : Messages ι) := P.weigh fun i b ↦ (x i b).residual fair
def V (x : Messages ι) := ∑ i,(P.n i:ℝ)*Row.cost (x i)
def receive (x : Messages ι) : Messages ι := fun i ↦ Row.out (x i)
def Htop (ι : Type) : Messages ι := fun _ _ ↦ Ch.full B₂
def Hbot (ι : Type) : Messages ι := fun _ _ ↦ Ch.null B₂

theorem weigh_diff (f g : ι → Bool → ℝ) :
    P.weigh f - P.weigh g = P.weigh fun i b ↦ f i b - g i b := by
  simp only [weigh,sum_sub_distrib,mul_sub]

theorem weigh_le {f g : ι → Bool → ℝ} (h : ∀ i b,f i b ≤ g i b) :
    P.weigh f ≤ P.weigh g :=
  sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum (fun b _ ↦ h i b))
    (by positivity))

theorem weigh_nn {f : ι → Bool → ℝ} (h : ∀ i b,0 ≤ f i b) : 0 ≤ P.weigh f :=
  sum_nonneg (fun i _ ↦ mul_nonneg (by positivity) (sum_nonneg fun b _ ↦ h i b))

theorem weigh_C {f : ι → Bool → ℝ} (h : ∀ i b,f i b ≤ 1) : P.weigh f ≤ P.C := by
  refine (P.weigh_le h).trans_eq ?_
  unfold weigh C
  apply Fintype.sum_congr
  intro i
  rw [Fintype.sum_bool]
  ring

theorem J_range (x : Messages ι) : P.J x ∈ Set.Icc (0:ℝ) P.C :=
  ⟨P.weigh_nn fun _ _ ↦ Ch.info_nonneg _ _,P.weigh_C fun _ _ ↦
    (Ch.info_le fair _).trans_eq FD.ent_fair⟩

theorem E_range (x : Messages ι) : P.E x ∈ Set.Icc (0:ℝ) P.C :=
  ⟨P.weigh_nn fun _ _ ↦ Ch.residual_nonneg _ _,P.weigh_C fun _ _ ↦
    (Ch.residual_le fair _).trans_eq FD.ent_fair⟩

theorem E_anti : Antitone P.E := fun _ _ h ↦
  P.weigh_le fun i b ↦ Ch.residual_anti _ (h i b)
theorem U_nn (x y : Messages ι) : 0 ≤ P.U x y := P.weigh_nn fun _ _ ↦ Ch.gain_nonneg _ _ _

omit [Fintype ι] in
theorem receive_mono : Monotone (receive (ι:=ι)) :=
  fun _ _ h i ↦ Row.mono (h i)

omit [Fintype ι] in
theorem bot_le (x : Messages ι) : Hbot ι ≤ x := fun _ _ ↦ Ch.null_le _
omit [Fintype ι] in
theorem le_top (x : Messages ι) : x ≤ Htop ι := fun _ _ ↦ Ch.le_full _

theorem check_change {x x' : Messages ι} (h : x ≤ x') :
    P.U (receive x') x' - P.U (receive x') x ≤ P.V x' - P.V x := by
  rw [U,U,weigh_diff,weigh,V,V,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,mul_comm 16,mul_assoc,Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Row.comparison (h i)) (by positivity)

theorem check_identity (x : Messages ι) :
    P.V x - P.U (receive x) x =
    ∑ i,(P.n i:ℝ) * totalCorrelation (x i false).spectrum (x i true).spectrum := by
  rw [V,U,weigh,← sum_sub_distrib]
  apply Fintype.sum_congr
  intro i
  rw [mul_comm 16,mul_assoc,Finset.mul_sum,← mul_sub,← Row.accounting]
  rfl

variable [DecidableEq ι] (Q : Ch P.Visible)

def R (y : Messages ι) := (P.seen Q y).info P.prior +
  ∑ i,(P.k i:ℝ)*(P.punct (y i false)).info fair

theorem site_change {x y : Messages ι} (h : x ≤ y) :
    P.U y (P.send Q y) - P.U x (P.send Q y) ≤ P.R Q y - P.R Q x := by
  rw [U,U,weigh_diff,weigh,R,R,add_sub_add_comm]
  simp only [Fintype.sum_bool,mul_add,sum_add_distrib]
  refine add_le_add (P.visible_step Q h) ?_
  · rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have ht : 16 * (P.n i:ℝ) = P.k i * (P.D:ℝ) := by
      exact_mod_cast (show 16*P.n i = P.k i * P.D by rw [P.sockets,mul_comm])
    rw [ht,mul_assoc,← mul_sub,send_punct]
    exact mul_le_mul_of_nonneg_left (P.punct_step (h i false)) (by positivity)

theorem site_identity (y : Messages ι) :
    P.R Q y = P.H₀ - P.G Q y - ∑ i,(P.k i:ℝ) * P.h y i := by
  unfold R H₀ G h
  simp only [Ch.residual,prior_ent,fair,FD.ent_fair,sum_add_distrib,
    mul_sub,mul_one,sum_sub_distrib]
  ring

theorem R_le (y : Messages ι) : P.R Q y ≤ P.H₀ := by
  rw [site_identity]
  exact (sub_le_self _ (sum_nonneg fun i _ ↦ mul_nonneg (by positivity)
    (P.h_range y i).1)).trans (sub_le_self _ (Ch.residual_nonneg _ _))

/-- The order and all local comparison assumptions of the shift theorem. -/
def system : Comparison (Messages ι) where
  R := P.R Q
  V := P.V
  U := P.U
  J := P.J
  entropy := P.E
  B := P.send Q
  D := receive
  ordered := receive_mono
  prior y x x' h := P.weigh_le (fun i b ↦ Ch.gain_anti fair (h i b) _)
  prior_hi y x x' h := by
    rw [U,U,E,E,weigh_diff,weigh_diff]
    exact P.weigh_le fun i b ↦ Ch.gain_drop fair (h i b) _
  gain_lo y y' x h := sub_nonneg.mpr (P.weigh_le fun i b ↦ Ch.gain_mono fair (h i b) _)
  gain_hi y y' x h := by
    rw [U,U,J,J,weigh_diff,weigh_diff]
    exact P.weigh_le fun i b ↦ Ch.gain_upper fair (h i b) _
  diminishing y y' x x' h g := by
    rw [U,U,U,U,weigh_diff,weigh_diff]
    exact P.weigh_le fun i b ↦ Ch.mixed fair (h i b) (g i b)
  site _ _ h := P.site_change Q h
  check _ _ h := P.check_change h

end Layout
end
end Capacity


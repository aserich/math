module

public import Capacity.Shaping
public import Capacity.Reliability

/-! Termination, bit counts, and physical lengths. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] (P : Layout ι)

theorem termination :
    ∃ (F : Band) (J T : ℕ),P.Steps 4 F.w F.L J T ∧
    ∀ i,F.w*(P.n i+P.k i) ≤ F.L := by
  obtain ⟨w,hw,hw'⟩ := large_nat (P.C/P.η) 1
  let L := w*(1+∑ i,(P.n i+P.k i))
  have hl : w ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  let F : Band := ⟨w,L,hw,hl⟩
  obtain ⟨J,hJ,hJ'⟩ := large_nat (4*P.C*w/P.η) 1
  obtain ⟨T,hT,hT'⟩ := large_nat (((L+J:ℕ):ℝ)*P.C/(w*P.η)) 1
  have hp : 0 < P.η := by unfold η;positivity
  have hw0 : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  refine ⟨F,J,T,⟨by norm_num,Nat.lt_of_lt_of_le hw hl,hJ,hT,?_,?_,?_⟩,?_⟩
  · apply (div_le_iff₀ hw0).mpr
    change P.C ≤ 4*P.η/4*w
    linarith only [(div_le_iff₀ hp).mp hw']
  · change 4*P.C*w ≤ J*(4*P.η)/4
    linarith only [(div_le_iff₀ hp).mp hJ']
  · change ((L+J:ℕ):ℝ)*P.C ≤ T*(w*(4*P.η/4))
    linarith only [(div_le_iff₀ (mul_pos hw0 hp)).mp hT']
  intro i
  exact Nat.mul_le_mul_left w (le_trans
    (single_le_sum (f:=fun i ↦ P.n i+P.k i) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
    (Nat.le_add_left _ _))

end Layout

namespace MAC

def lengths {ι : Type} (R : ι → ℝ) (n : ℕ) (i : ι) := ⌊(n:ℝ)*R i⌋₊

structure Family {ι : Type} [Fintype ι] (X : ι → Type) where
  U : Shape X
  F : Band
  J : ℕ
  T : ℕ
  step : U.P.Steps 4 F.w F.L J T
  boundary : ∀ i,F.w*(U.P.n i+U.P.k i) ≤ F.L

variable {ι : Type} [Fintype ι] {X : ι → Type}
namespace Family
variable (A : Family X)

def plan : Plan ι := ⟨A.U.P,A.F,A.J,A.T,A.step⟩
abbrev net (s : ℕ) := A.plan.net s
abbrev Time (s : ℕ) := Fin A.U.B × (A.net s).Loc
def uses (s : ℕ) := A.plan.size s * A.U.B
abbrev bits (R : ι → ℝ) (s : ℕ) := lengths R (A.uses s)
def rate (R : ι → ℝ) (s : ℕ) (i : ι) := (A.bits R s i:ℝ)/A.uses s
abbrev rounds := A.plan.rounds

theorem card_time (s : ℕ) : Fintype.card (A.Time s) = A.uses s := by
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm];rfl

theorem grows : Tendsto A.uses atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_mul_of_pos_right _ A.U.hB) A.plan.size_grows

theorem uses_pos (s : ℕ) : 0 < A.uses s := Nat.mul_pos (A.plan.size_pos s) A.U.hB

theorem room {R : ι → ℝ} (hf : A.U.fits R) (hR : ∀ i, 0 ≤ R i) (s : ℕ) :
    (A.net s).Room (A.bits R s) := by
  intro i
  let g := Fintype.card (A.net s).H.G
  have he : A.uses s = A.F.L*g*A.U.B := by rw [uses,Plan.size,Net.card_loc];rfl
  have ht := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (A.uses s)) (hR i))
  have hy : (A.bits R s i:ℝ) ≤ ↑(A.F.L*g*A.U.B)*R i := by
    refine ht.trans_eq ?_
    rw [he]
  have hw := Nat.mul_le_mul_right g (A.boundary i)
  have hw' : ((A.F.w:ℝ)*(A.U.P.n i+A.U.P.k i)*g) ≤ A.F.L*g := by exact_mod_cast hw
  have hx := mul_le_mul_of_nonneg_left (hf i) (show (0:ℝ) ≤ (A.F.L:ℝ)*g by positivity)
  change A.bits R s i + A.F.w*(A.U.P.n i+A.U.P.k i)*g ≤ A.F.L*A.U.P.k i*g
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast at hy ⊢
  linarith only [hw',hx,hy]

theorem rate_range {R : ι → ℝ} (hR : ∀ i, 0 ≤ R i) (s : ℕ) (i : ι) :
    R i - 1/(A.uses s:ℝ) ≤ A.rate R s i ∧ A.rate R s i ≤ R i := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr (A.uses_pos s)
  unfold rate bits lengths
  rw [le_div_iff₀ hn,div_le_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']
  constructor
  · linarith only [Nat.lt_floor_add_one ((A.uses s:ℝ)*R i)]
  rw [mul_comm (R i)]
  exact Nat.floor_le (mul_nonneg hn.le (hR i))

theorem rates {R : ι → ℝ} (hR : ∀ i, 0 ≤ R i) (i : ι) :
    Tendsto (fun s ↦ A.rate R s i) atTop (𝓝 (R i)) := by
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp A.grows
  have hx : Tendsto (fun s ↦ R i-1/(A.uses s:ℝ)) atTop (𝓝 (R i)) := by
    simpa only [Function.comp_def,sub_zero] using
      (tendsto_const_nhds (x:=R i)).sub (tendsto_const_nhds.div_atTop he (a:=(1:ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hx tendsto_const_nhds
    (fun s ↦ (A.rate_range hR s i).1) (fun s ↦ (A.rate_range hR s i).2)

variable [DecidableEq ι]

theorem rapid (p : ℕ) :
    Tendsto (fun s ↦ (A.uses s:ℝ)^p*A.plan.error s) atTop (𝓝 0) := by
  have h := (A.plan.reliable p).const_mul ((A.U.B:ℝ)^p)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun s ↦ ?_)
  dsimp only [uses]
  rw [Nat.cast_mul,mul_pow]
  ring

end Family
end MAC
end
end Capacity


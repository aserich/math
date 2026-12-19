module

public import Capacity.Resolution

/-! Local posterior identities for fixed points specified by arbitrary
increasing sequences of finite resolutions. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
    (Q : Ch P.Visible)

structure Progressive where
  x : ℕ → Messages ι
  y : ℕ → Messages ι
  incX : Monotone x
  incY : Monotone y
  B : ∀ i b,Resolution.Same (fun n ↦ x n i b) (fun n ↦ P.send Q (y n) i b)
  D : ∀ i b,Resolution.Same (fun n ↦ y n i b) (fun n ↦ receive (x n) i b)

variable {P Q}
namespace Progressive
variable (A : P.Progressive Q)

abbrev source (i : ι) (b : Bool) := fun n ↦ A.x n i b
abbrev answer (i : ι) (b : Bool) := fun n ↦ A.y n i b
abbrev check (i : ι) (b : Bool) := fun n ↦ receive (A.x n) i b
abbrev site (i : ι) (b : Bool) := fun n ↦ P.send Q (A.y n) i b

theorem incS (i : ι) (b : Bool) : Monotone (A.source i b) :=
  fun _ _ h ↦ A.incX h i b
theorem incA (i : ι) (b : Bool) : Monotone (A.answer i b) :=
  fun _ _ h ↦ A.incY h i b
theorem incC (i : ι) (b : Bool) : Monotone (A.check i b) :=
  fun _ _ h ↦ receive_mono (A.incX h) i b
theorem incB (i : ι) (b : Bool) : Monotone (A.site i b) :=
  fun _ _ h ↦ P.send_mono Q (A.incY h) i b

def res (i : ι) (b : Bool) := Resolution.H (A.answer i b)
def post (i : ι) (b : Bool) := Resolution.H (Resolution.pair (A.source i b) (A.answer i b))
def gain (i : ι) (b : Bool) := Resolution.H (A.source i b) - A.post i b
def row (i : ι) := ⨅ n,Row.cost (A.x n i)
def corr (i : ι) := A.row i - ∑ b,16*A.gain i b
def excess (i : ι) := A.corr i - (A.post i false+(1-A.post i false)*A.post i true)
def missing := ⨅ n,P.G Q (A.y n)
def cost := P.H₀ - A.missing + ∑ i, ((P.n i:ℝ)*A.corr i - P.k i*A.post i false)

theorem post_range (i : ι) (b : Bool) : A.post i b ∈ Set.Icc (0:ℝ) 1 :=
  Resolution.range _

theorem site_lim (i : ι) (b : Bool) :
    Tendsto (fun n ↦ if b then P.v Q (A.y n) i else P.h (A.y n) i)
      atTop (𝓝 (A.post i b)) := by
  have he := (A.B i b).context (A.incS i b) (A.incB i b) (A.incA i b)
  rw [post,he]
  simpa only [site,answer,Resolution.pair,P.send_full] using
    Resolution.hlim (Resolution.pair_mono (A.incB i b) (A.incA i b))

theorem check_lim (i : ι) (b : Bool) :
    Tendsto (fun n ↦ Row.post (A.x n i) b) atTop (𝓝 (A.post i b)) := by
  rw [post,Resolution.swap,(A.D i b).context (A.incA i b) (A.incC i b) (A.incS i b),
    Resolution.swap]
  exact Resolution.hlim (Resolution.pair_mono (A.incS i b) (A.incC i b))

theorem row_lim (i : ι) : Tendsto (fun n ↦ Row.cost (A.x n i)) atTop (𝓝 (A.row i)) := by
  apply tendsto_atTop_ciInf
  · intro j k h
    exact Ch.residual_anti _ (Ch.check_mono (x:=Row.incoming (A.x j i))
      (x':=Row.incoming (A.x k i)) (fun l ↦ A.incX h i l.1))
  exact ⟨0,by rintro _ ⟨n,rfl⟩;exact Ch.residual_nonneg _ _⟩

theorem res_lim (i : ι) (b : Bool) :
    Tendsto (fun n ↦ (Row.out (A.x n i) b).residual fair) atTop (𝓝 (A.res i b)) := by
  rw [res,(A.D i b).eq]
  exact Resolution.hlim (A.incC i b)

theorem gain_lim (i : ι) (b : Bool) :
    Tendsto (fun n ↦ (A.y n i b).gain fair (A.x n i b)) atTop (𝓝 (A.gain i b)) :=
  Resolution.gLim (A.incS i b) (A.incA i b)

theorem check_gain_lim (i : ι) (b : Bool) :
    Tendsto (fun n ↦ (Row.out (A.x n i) b).gain fair (A.x n i b)) atTop (𝓝 (A.gain i b)) := by
  rw [gain,post,Resolution.swap,(A.D i b).context (A.incA i b) (A.incC i b) (A.incS i b),
    Resolution.swap]
  exact Resolution.gLim (A.incS i b) (A.incC i b)

theorem corr_lim (i : ι) :
    Tendsto (fun n ↦ Row.corr (A.x n i)) atTop (𝓝 (A.corr i)) := by
  have he (n : ℕ) : Row.corr (A.x n i) =
      Row.cost (A.x n i) - ∑ b,16*(Row.out (A.x n i) b).gain fair (A.x n i b) :=
    (Row.accounting _).symm
  rw [funext he]
  exact (A.row_lim i).sub (tendsto_finsetSum univ fun b _ ↦
    (A.check_gain_lim i b).const_mul 16)

theorem excess_lim (i : ι) :
    Tendsto (fun n ↦ Row.excess (A.x n i)) atTop (𝓝 (A.excess i)) :=
  (A.corr_lim i).sub ((A.check_lim i false).add
    (((A.check_lim i false).const_sub 1).mul (A.check_lim i true)))

theorem excess_nn (i : ι) : 0 ≤ A.excess i :=
  ge_of_tendsto (A.excess_lim i) (Eventually.of_forall fun _ ↦ Row.excess_nn _)

theorem stable (i : ι) (q b : Bool) :
    (1-A.res i q)*A.res i b^2 ≤ 8192*A.excess i := by
  refine le_of_tendsto_of_tendsto'
    (((A.res_lim i q).const_sub 1).mul ((A.res_lim i b).pow 2))
    ((A.excess_lim i).const_mul 8192) fun n ↦ ?_
  simpa only [Ch.residual,FD.ent_fair,sub_sub_cancel] using Row.stable (A.x n i) q b

end Progressive
end Layout
end
end Capacity


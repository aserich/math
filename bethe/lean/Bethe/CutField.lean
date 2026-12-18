module
public import Bethe.SubstituteOrder

@[expose] public section
namespace Bethe.Tree.Omit
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n r i j R : ℕ} {a b c W t : ℝ} {x y : T.V → ℝ}
    {v : T.V} {A B : T.Omit N}

variable (A)

def signal (c W : ℝ) (x : T.V → ℝ) (v : T.V) (i : ℕ) :=
  if A.drop v i then toll c W else T.receive c (T.msg c x) v i

def depth (c W : ℝ) (x : T.V → ℝ) (v : T.V) :=
  T.b v + T.star (A.signal c W x) v

/-- This outgoing field makes sense also at a deleted incidence. -/
def out (c W : ℝ) (x : T.V → ℝ) (v : T.V) (i : ℕ) :=
  if A.drop v i then logOdds c (x v) - toll c W else T.msg c x v i

theorem signal_m (hc : 0 < c) (hx : T.Trial c x) (W : ℝ) : T.Messages (A.signal c W x) :=
  fun i => Measurable.ite (A.test i) measurable_const ((hx.msg_m hc).received c i)

theorem depth_m (hc : 0 < c) (hx : T.Trial c x) (W : ℝ) :
    Measurable (A.depth c W x) := T.mb.add (T.mstar (A.signal_m hc hx W))

theorem out_m (hc : 0 < c) (hx : T.Trial c x) (W : ℝ) : T.Messages (A.out c W x) :=
  fun i => Measurable.ite (A.test i)
    ((((measurable_const.mul hx.meas).div (measurable_const.sub hx.meas)).log).sub_const _)
    (hx.msg_m hc i)

theorem signal_abs (hc : 0 < c) (hW : T.Bounded W) (x : T.V → ℝ) (v : T.V) (i : ℕ) :
    |A.signal c W x v i| ≤ toll c W := by
  unfold signal
  split
  · exact (abs_of_nonneg (toll_nn _ _)).le
  exact (g_abs hc (T.hw _ _) _).trans (toll_le hc (T.hw v i) (hW.2.2 _ _))

theorem depth_int (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) (hx : T.Trial c x) :
    Integrable (A.depth c W x) T.μ :=
  (fields_int hW).add (T.star_int hf (A.signal_m hc hx W)
    (fun _ _ _ => A.signal_abs hc hW x _ _))

theorem depth_abs (hc : 0 < c) (hW : T.Bounded W) (x : T.V → ℝ) (v : T.V) :
    |A.depth c W x v| ≤ W + T.degree v*toll c W :=
  (abs_add_le ..).trans (add_le_add ((abs_of_nonneg (T.hb _)).trans_le (hW.2.1 _))
    (T.star_bound fun _ _ => A.signal_abs hc hW x _ _))

theorem depth_eq (c W : ℝ) (x : T.V → ℝ) (v : T.V) :
    A.depth c W x v = (A.net c W).total c (A.net c W).b (T.msg c x) v := by
  change T.b v + T.star (A.signal c W x) v = T.b v + T.star (A.extra c W) v +
    ∑ i ∈ (T.ports v).filter (A.live v), T.receive c (T.msg c x) v i
  rw [add_assoc,star,star,sum_filter,← sum_add_distrib]
  exact congrArg (T.b v + ·) (sum_congr rfl fun i _ => by
    by_cases h : A.drop v i <;> simp [extra,live,signal,h])

theorem depth_root (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hx : (A.net c W).Wins c x) :
    ∀ᵐ v ∂T.μ, x v = spin c (A.depth c W x v) := by
  have he := (hx.bp hc (A.bounded hW c) (A.finite hf _ _)).root
  exact he.mono fun v h => h.trans (congrArg (spin c) (A.depth_eq c W x v).symm)

theorem depth_balance (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hx : (A.net c W).Wins c x) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, A.out c W x v i + A.signal c W x v i = A.depth c W x v := by
  have he := (hx.bp hc (A.bounded hW c) (A.finite hf _ _)).solved.balance
  filter_upwards [A.depth_root hc hW hf hx,show ∀ᵐ v ∂T.μ,
    ∀ i ∈ (A.net c W).ports v, T.msg c x v i + T.receive c (T.msg c x) v i =
      (A.net c W).total c (A.net c W).b (T.msg c x) v from he] with v hv h i hi
  by_cases hh : A.drop v i
  · rw [out,signal,ite_eq_left hh,ite_eq_left hh,hv,odds_spin hc,sub_add_cancel]
  rw [out,signal,ite_eq_right hh,ite_eq_right hh,A.depth_eq]
  exact h i ((A.mem c W).mpr ⟨hi,hh⟩)

theorem out_eq (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hx : (A.net c W).Wins c x) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v,
      A.out c W x v i = T.b v + ∑ j ∈ (T.ports v).erase i, A.signal c W x v j := by
  filter_upwards [A.depth_balance hc hW hf hx] with v h i hi
  apply add_right_cancel (b:=A.signal c W x v i)
  rw [h i hi,add_assoc,sum_erase_add _ _ hi]
  rfl

end
end Bethe.Tree.Omit

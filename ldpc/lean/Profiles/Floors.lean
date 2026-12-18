module
public import Profiles.Counting
public import Sockets.Thinning

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}
variable {d₀ : A → Slots T} {u : A → ℝ}

def scale (n : ℕ) := (n:ℝ) + 1
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale;positivity
def units (n : ℕ) (x : ℝ) := ⌊scale n * x⌋₊
def target (n : ℕ) (x : ℝ) := units n x + 1
def ratio (n : ℕ) (x : ℝ) := (units n x:ℝ) / scale n
def budget (n : ℕ) (x : ℝ) := (target n x:ℝ) / scale n

theorem unit_le (n) (hx : 0 ≤ a) : (units n a:ℝ) ≤ scale n * a :=
  Nat.floor_le (mul_nonneg (scale_pos _).le hx)
theorem ratio_le (n) (hx : 0 ≤ a) : ratio n a ≤ a :=
  (div_le_iff₀' (scale_pos _)).mpr (unit_le _ hx)
theorem unit_strict (n : ℕ) (a : ℝ) : scale n * a < (target n a:ℝ) := by
  simpa only [target,units,Nat.cast_succ] using Nat.lt_floor_add_one (scale n * a)
theorem above (n : ℕ) (a : ℝ) : a < budget n a :=
  (lt_div_iff₀' (scale_pos _)).mpr (unit_strict _ _)

theorem ratio_limit (hx : 0 ≤ a) : Tendsto (fun n => ratio n a) atTop (𝓝 a) := by
  have he : Tendsto (fun n => a - 1 / scale n) atTop (𝓝 a) := by
    simpa [scale] using (tendsto_const_nhds (x := a)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds ?_
    (fun n => ratio_le n hx)
  intro n
  have hh := above n a
  rw [budget,target,Nat.cast_succ,add_div] at hh
  exact sub_le_iff_le_add.mpr hh.le

theorem budget_limit (hx : 0 ≤ a) : Tendsto (fun n => budget n a) atTop (𝓝 a) := by
  simpa only [budget,target,Nat.cast_succ,ratio,scale,add_div,add_zero] using
    (ratio_limit hx).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

namespace Stock
variable (p : Stock d₀)
theorem kept_finite (n : ℕ) : {i | 0 < units n (p.wt i)}.Finite := by
  have h := (p.mass.mul_left (scale n)).summable.tendsto_cofinite_zero
  have he := eventually_cofinite.mp (h.eventually (gt_mem_nhds zero_lt_one))
  exact he.subset fun i hi => not_lt.mpr (Nat.floor_pos.mp hi)

def keep (n : ℕ) : Finset A := (p.kept_finite n).toFinset
theorem keep_iff (n : ℕ) (i : A) : i ∈ p.keep n ↔ 0 < units n (p.wt i) :=
  Set.Finite.mem_toFinset _

abbrev Copies (n : ℕ) := Σ i : p.keep n, Fin (units n (p.wt i.val))
def copy (n : ℕ) (i : p.Copies n) := i.1.val

theorem copy_sum (n : ℕ) (f : A → ℝ) :
    (∑ i, f (p.copy n i)) = ∑ i ∈ p.keep n, units n (p.wt i) * f i := by
  rw [Fintype.sum_sigma,Finset.sum_subtype (p.keep n) (F := (inferInstance : Fintype ↥(p.keep n))) (p := fun i => i ∈ p.keep n)
    (fun _ => Iff.rfl)]
  simp [copy]

theorem copy_count (n : ℕ) (i : A) : count (p.copy n) i = units n (p.wt i) := by
  classical
  have hh := p.copy_sum n (fun j => if j = i then 1 else 0)
  rw [count_eq]
  by_cases h : i ∈ p.keep n
  · simpa [h,mul_ite] using hh
  have he : units n (p.wt i) = 0 := Nat.eq_zero_of_not_pos (by rwa [← p.keep_iff])
  simpa [h,mul_ite,he] using hh
end Stock

end
end Profiles


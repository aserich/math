module
public import Profiles.Channels
public import Profiles.Model

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}
variable {d₀ : A → Slots T} {u : A → ℝ}

def Slots.size (v : Slots T) := (1:ℝ) + v.degree
theorem Slots.one_le (v : Slots T) : 1 ≤ v.size := le_add_of_nonneg_right (by positivity)
theorem Slots.pos (v : Slots T) : 0 < v.size := zero_lt_one.trans_le v.one_le

/-- Only one finite moment, even when the degree support is unbounded. -/
structure Stock (d : A → Slots T) where
  wt : A → ℝ
  nn : ∀ i, 0 ≤ wt i
  finite : Summable fun a => wt a * (d a).size

namespace Stock
variable (p : Stock d₀)

def eval (f : A → ℝ) := ∑' i, p.wt i * f i
def total := p.eval fun a => (d₀ a).size
def amount := p.eval fun _ => 1
def slots := p.eval fun a => (d₀ a).degree

def coord := (p.wt,p.total)
instance : TopologicalSpace (Stock d₀) := TopologicalSpace.induced coord inferInstance

theorem coord_ct : Continuous (coord (d₀ := d₀)) := continuous_induced_dom

theorem wt_ct (a : A) : Continuous fun p : Stock d₀ => p.wt a :=
  (continuous_apply a).comp coord_ct.fst

theorem total_ct : Continuous (total (d₀ := d₀)) := coord_ct.snd

theorem tendsto {s : Z → Stock d₀}
    (h : ∀ a, Tendsto (fun z => (s z).wt a) L (𝓝 (p.wt a)))
    (hm : Tendsto (fun z => (s z).total) L (𝓝 p.total)) : Tendsto s L (𝓝 p) := by
  rw [show 𝓝 p = comap coord (𝓝 p.coord) from nhds_induced _ _,tendsto_comap_iff]
  exact (tendsto_pi_nhds.mpr h).prodMk_nhds hm

theorem supported {f : A → ℝ} (h : ∀ i, |f i| ≤ c * (d₀ i).size) :
    HasSum (fun i => p.wt i * f i) (p.eval f) := by
  apply Summable.hasSum
  apply dominated (p.finite.mul_left c)
  intro i
  rw [abs_mul,abs_of_nonneg (p.nn _),mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h _) (p.nn _)

theorem bounded {f : A → ℝ} (h : ∀ i, |f i| ≤ c) :
    HasSum (fun i => p.wt i * f i) (p.eval f) :=
  p.supported (c := c) fun i => (h i).trans (le_mul_of_one_le_right
    ((abs_nonneg _).trans (h i)) (d₀ i).one_le)

theorem mass : HasSum p.wt p.amount := by
  simpa only [amount,mul_one] using p.bounded (f := fun _ => 1) (c := 1) (by simp)

theorem weight : HasSum (fun a => p.wt a * (d₀ a).size) p.total :=
  p.finite.hasSum

theorem ports : HasSum (fun i => p.wt i * (d₀ i).degree) p.slots :=
  p.supported (c := 1) fun _ => by simp [Slots.size]

theorem total_eq : p.total = p.amount + p.slots := by
  apply p.weight.unique
  simpa only [Slots.size,mul_add,mul_one] using p.mass.add p.ports

theorem eval_ct [TopologicalSpace Z] {s : Z → Stock d₀} {f : Z → A → ℝ}
    (hs : Continuous s) (hf : ∀ i, Continuous fun z => f z i)
    (h : ∀ z i, |f z i| ≤ c * (d₀ i).size) :
    Continuous fun z => (s z).eval (f z) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hw (i) := ((wt_ct i).comp hs).continuousAt (x := z)
  refine tails (fun w => (s w).supported (h w)) (fun w => (s w).weight.mul_left c)
    (fun w i => ?_) (fun i => (hw i).mul (hf i).continuousAt)
    (fun i => ((hw i).mul_const (d₀ i).size).const_mul c)
    ((s z).supported (h z)) ((s z).weight.mul_left c)
    ((total_ct.comp hs).continuousAt.const_mul c)
  rw [abs_mul,abs_of_nonneg ((s w).nn _),mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h w _) ((s w).nn _)

theorem amount_ct : Continuous (amount (d₀ := d₀)) :=
  eval_ct (s := id) (f := fun _ _ => 1) (c := 1) continuous_id (fun _ => continuous_const)
    fun _ i => by simpa using (d₀ i).one_le

theorem slots_ct : Continuous (slots (d₀ := d₀)) :=
  eval_ct (s := id) (f := fun _ i => (d₀ i).degree) (c := 1) continuous_id
    (fun _ => continuous_const) fun _ _ => by simp [Slots.size]

end Stock

end
end Profiles


module
public import Profiles.Stock
public import Profiles.Names

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}
variable {d₀ : A → Slots T} {u : A → ℝ}

variable [DecidableEq T]
def Slots.qty (s : Slots T) (l : T) : ℝ := ∑ i, if s.tag i = l then 1 else 0
theorem Slots.qty_eq (s : Slots T) (l : T) : s.qty l = count s.tag l := by
  simp [qty,count_eq]

theorem Slots.qty_range (s : Slots T) (l : T) : s.qty l ∈ Set.Icc (0:ℝ) s.size := by
  rw [qty_eq,count_eq]
  exact ⟨by positivity,by
    have hc : #{i | s.tag i = l} ≤ s.degree := by simpa using card_le_univ {i | s.tag i = l}
    exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_left zero_le_one)⟩

theorem Slots.sum_qty [Fintype T] (s : Slots T) : ∑ l, s.qty l = s.degree := by
  unfold qty
  rw [sum_comm]
  simp

namespace Stock
variable (p : Stock d₀)

def quota (l : T) := p.eval fun i => (d₀ i).qty l

theorem quota_sum (l : T) : HasSum (fun i => p.wt i * (d₀ i).qty l) (p.quota l) :=
  p.supported (c := 1) fun i => by
    have hh := (d₀ i).qty_range l
    rw [abs_of_nonneg hh.1,one_mul]; exact hh.2

theorem quota_ct (l : T) : Continuous fun p : Stock d₀ => p.quota l :=
  eval_ct (s := id) (f := fun _ i => (d₀ i).qty l) (c := 1) continuous_id
    (fun _ => continuous_const) fun _ i => by
      have hh := (d₀ i).qty_range l
      rw [abs_of_nonneg hh.1,one_mul];exact hh.2

theorem sum_quota [Fintype T] : ∑ l, p.quota l = p.slots := by
  have he := hasSum_sum (s := univ) (fun l _ => p.quota_sum l)
  simp_rw [← mul_sum,Slots.sum_qty] at he
  exact he.unique p.ports

def pick (l : T) (i : Pins d₀) :=
  if colors d₀ i = l then p.wt i.1 / p.quota l else 0

theorem law (l : T) (h : 0 < p.quota l) : Mix (p.pick l) := by
  have hn (i) : 0 ≤ p.pick l i := by
    unfold pick
    split
    · exact div_nonneg (p.nn _) h.le
    · exact le_rfl
  have he (x : A) : (∑' j, p.pick l ⟨x,j⟩) = p.wt x * (d₀ x).qty l / p.quota l := by
    simp only [Slots.qty,tsum_fintype,pick,colors,mul_sum,Finset.sum_div,mul_ite,ite_div,
      mul_one,mul_zero,zero_div]
    rfl
  have hg := (p.quota_sum l).div_const (p.quota l)
  rw [div_self h.ne'] at hg
  have hs : Summable (p.pick l) := (summable_sigma_of_nonneg hn).mpr
    ⟨fun _ => (hasSum_fintype _).summable,by simp_rw [he];exact hg.summable⟩
  refine ⟨hn,hs.hasSum_iff.mpr ?_⟩
  rw [hs.tsum_sigma]
  simp_rw [he];exact hg.tsum_eq

theorem pick_ct [TopologicalSpace Z] {s : Z → Stock d₀} (hs : Continuous s) (l : T)
    (h : ∀ z, 0 < (s z).quota l) (i : Pins d₀) :
    Continuous fun z => (s z).pick l i := by
  unfold pick
  split_ifs
  · exact ((wt_ct _).comp hs).div ((quota_ct l).comp hs) fun z => (h z).ne'
  · exact continuous_const

theorem pick_sum (l : T) (h : 0 < p.quota l) {f : Pins d₀ → ℝ}
    (hf : ∀ i, |f i| ≤ c) :
    HasSum (fun z => p.pick l z * f z)
      (p.eval (fun a => ∑ j, if (d₀ a).tag j = l then f ⟨a,j⟩ else 0) / p.quota l) := by
  have he := p.law l h
  have hs : Summable (fun z => p.pick l z * f z) := by
    apply dominated (he.prob.mul_right c).summable
    intro i
    rw [abs_mul,abs_of_nonneg (he.nn _)]
    exact mul_le_mul_of_nonneg_left (hf _) (he.nn _)
  rw [hs.hasSum_iff,hs.tsum_sigma,eval,← tsum_div_const]
  refine tsum_congr fun a => ?_
  simp only [tsum_fintype,pick,colors,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : (d₀ a).tag j = l <;> simp [hj]
  ring

end Stock

end
end Profiles


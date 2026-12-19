module
public import OddSpin.ContactGame

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Passing the saddle comparison to the closure

At a fixed first variable use a sequence of almost-best controls.
Compactness gives one limiting second variable. This is done first for
finite marks and only afterwards for a point of the closure. -/
open Moment
variable {k L : ℕ} {β c : ℝ} {d : ℝ≥0}

lemma near_sup (d : ℝ≥0) (β : ℝ) (W : Stationary.Trial L) (k : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∃ M : Menu L k, upperValue d (signedTable k β) L - ε ≤
      Replacement.game d (signedTable k β) W.outer M := by
  let : Nonempty (Menu L k) := ⟨W.partners k⟩
  by_contra! hh
  have he := (upperValue_le d (signedTable k β) W.outer).trans (ciSup_le fun M => (hh M).le)
  exact (sub_lt_self _ h).not_ge he

lemma best_finite (hc : 0 ≤ c) (hd : 0<d) (ha : Tiny (Real.tanh β))
    (h : calibrated k d c (Real.tanh β)) (v : Record) :
    ∃ y ∈ domain,
      value k d β ≤ Moment.game k c (Real.tanh β) (S c (Real.tanh β)) v.box y := by
  obtain ⟨W,hW⟩ := approximate_trial v
  choose M hM using fun n => near_sup d β (W n) k
    (show (0:ℝ) < 1 / (n+1:ℝ) by positivity)
  obtain ⟨y,hy,φ,hφ,hp⟩ := domain_compact (fun i => (path (M i)).box)
    (fun i => (path (M i)).mem)
  have he := star_game_limit hc ha k (fun j => (row (W (φ j))).mem)
    (fun j => (path (M (φ j))).mem) v.mem hy (fun i => (hW i).comp hφ.tendsto_atTop) hp
  have hf := ((upper_limit k hd β).sub tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  rw [sub_zero] at hf
  refine ⟨y,hy,le_of_tendsto_of_tendsto hf he (Eventually.of_forall fun j => ?_)⟩
  simp only [Function.comp_apply,←dictionary hc ha h]
  rw [sub_right_comm]
  exact sub_le_sub (hM (φ j)) le_rfl

lemma best (hc : 0 ≤ c) (hd : 0<d) (ha : Tiny (Real.tanh β))
    (h : calibrated k d c (Real.tanh β)) :
    ∀ v ∈ domain, ∃ y ∈ domain, value k d β ≤ Moment.game k c (Real.tanh β) (S c (Real.tanh β)) v y := by
  intro v hv
  obtain ⟨u,hu⟩ := hv.2.2
  choose z hz he using fun n => best_finite hc hd ha h (u n)
  obtain ⟨y,hy,φ,hφ,hp⟩ := domain_compact z hz
  have hf := star_game_limit hc ha k (fun j => (u (φ j)).mem)
    (fun j => hz (φ j)) hv hy (fun i => (hu i).comp hφ.tendsto_atTop) hp
  exact ⟨y,hy,ge_of_tendsto hf (Eventually.of_forall fun n => he (φ n))⟩

theorem equilibrium (hk : 0<k) (hc : 0<c) (hd : 0<d) (ha : Tiny (Real.tanh β))
    (h : calibrated k d c (Real.tanh β)) :
    ∃ x, Solution k c (Real.tanh β) x ∧
      value k d β = Moment.game k c (Real.tanh β) (S c (Real.tanh β)) x (x^k) := by
  obtain ⟨x,hx,hf,he⟩ := limit_point hk hc.le hd ha h
  have hm := fun y hy => strict_touch hc ha hk hx hf (y:=y) hy
  exact ⟨x,⟨hf,⟨hx,domain_pow hx k hk,fun y hy => (hm y hy).1,fun y hy => (hm y hy).2,
    he ▸ best hc.le hd ha h⟩⟩,he⟩

theorem physical_equilibrium (hk : 0<k) {a b : ℝ} (hb : 0<b) (ha : Tiny a) :
    Attained k ((k+1:ℝ)*b^2) b a := by
  let d := (b^2/a^2).toNNReal
  have h0 := ha.1
  have hp : (d:ℝ) = b^2/a^2 := Real.coe_toNNReal _ (by positivity)
  have hd : 0<d := NNReal.coe_pos.mp (hp.symm ▸ (show (0:ℝ)<b^2/a^2 by positivity))
  have ht := Real.tanh_artanh (abs_lt.mp ha.abs)
  have ht' : Tiny (Real.tanh (Real.artanh a)) := ht.symm ▸ ha
  have h : calibrated k d ((k+1:ℝ)*b^2) (Real.tanh (Real.artanh a)) := by
    rw [calibrated,hp,ht]; field_simp
  obtain ⟨x,hx,he⟩ := equilibrium hk (by positivity) hd ht' h
  have hf := limit k hd (Real.artanh a)
  rw [ht] at hx he
  rw [hp,he] at hf
  exact ⟨x,hx,hf⟩


end
end OddSpin.Link

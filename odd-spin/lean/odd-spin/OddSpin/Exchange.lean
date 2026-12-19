module
public import OddSpin.OldSwap

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Exchangeability and arbitrary restrictions -/

open Equiv

variable {n i j l : ℕ} {T : Shape} {σ : ℕ → ℕ}

lemma conj_swap (h : i < j) :
    swap i (j+1) = (swap j (j+1)) * (swap i j * swap j (j+1)) := by
  ext x
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases hi : x = i
  · subst x
    rw [swap_apply_left,swap_apply_of_ne_of_ne h.ne (by omega),swap_apply_left,swap_apply_left]
  by_cases hj : x = j
  · subst x
    rw [swap_apply_of_ne_of_ne hi (by omega),swap_apply_left,
      swap_apply_of_ne_of_ne (by omega : j+1 ≠ i) (by omega),swap_apply_right]
  by_cases h' : x = j+1
  · subst x
    rw [swap_apply_right,swap_apply_right,swap_apply_right,swap_apply_of_ne_of_ne h.ne (by omega)]
  rw [swap_apply_of_ne_of_ne hi h',swap_apply_of_ne_of_ne hj h',swap_apply_of_ne_of_ne hi hj,
    swap_apply_of_ne_of_ne hj h']

lemma Within.compose {σ τ : Perm ℕ} (h : Within n σ) (g : Within n τ) :
    Within n (τ * σ) := fun i => (g (σ i)).trans (h i)

lemma swap_lt (h : i ≤ j) (hj : j < n) : Correct n n (swap i j) := by
  induction j with
  | zero =>
    have : i=0 := by omega
    rw [this,swap_self]
    exact correct_id n
  | succ j ih =>
    rcases h.eq_or_lt with he|hl
    · rw [he,swap_self]
      exact correct_id n
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|hlt
    · rw [he]; exact adjacent _ hj
    have hv := adjacent j hj
    have hu := ih hlt.le (by omega)
    have h₁ := within_swap (by omega : j < n) hj
    have h₂ := within_swap (by omega : i < n) (by omega : j < n)
    rw [conj_swap hlt]
    exact (hv.combine h₁.fn hu).combine (h₁.compose h₂).fn hv

theorem swap_correct (hi : i < n) (hj : j < n) : Correct n n (swap i j) := by
  rcases le_total i j with h|h
  · exact swap_lt h hj
  rw [swap_comm]
  exact swap_lt h hi

lemma complete (h : n ≤ l) (hv : ∀ i < n, σ i < l) (hi : InjOn σ (Iio n)) :
    ∃ τ : Perm ℕ, Within l τ ∧ Correct l l τ ∧ ∀ i < n, τ i = σ i := by
  induction n with
  | zero =>
    exact ⟨Equiv.refl ℕ,fun _ => Iff.rfl,correct_id _,fun i hh => by omega⟩
  | succ n ih =>
    obtain ⟨τ,hτ,hc,ht⟩ := ih (by omega) (fun i h => hv i (by omega))
      (hi.mono (Iio_subset_Iio (Nat.le_succ _)))
    have he := hv n (by omega)
    have hf := hτ.fn n h
    refine ⟨swap (τ n) (σ n)*τ,hτ.compose (within_swap hf he),
      hc.combine hτ.fn (swap_correct hf he),?_⟩
    intro i hil
    rw [Perm.mul_apply]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hil) with rfl|h'
    · rw [swap_apply_left]
    have hd : τ i ≠ τ n := τ.injective.ne h'.ne
    have hd' : τ i ≠ σ n := by
      rw [ht i h']
      exact fun heq => h'.ne (hi hil (Nat.lt_succ_self _) heq)
    rw [swap_apply_of_ne_of_ne hd hd',ht i h']

theorem sample (h : n ≤ l) (hv : ∀ i < n, σ i < l) (hi : InjOn σ (Iio n)) :
    MeasurePreserving (pick n σ) (law l) (law n) := by
  obtain ⟨τ,_,hc,he⟩ := complete h hv hi
  rw [← show pick n (τ ∘ id) = pick n σ from funext (pick_congr he)]
  exact (restrict h).combine (fun _ hi => hi.trans_le h) hc

theorem two_paths : MeasurePreserving (fun T => T 0 1) (law 2) Replica.unit := by
  let f := fun x : Shape × ℝ => add x.1 1 0 x.2
  have hm : Measurable (fun T : Shape => T 0 1) := by fun_prop
  refine ⟨hm,?_⟩
  have he : law 2 = ((law 1).prod Replica.unit).map f := by
    rw [law_step (by decide : 0<1),next]
    simp [f,branch]
  rw [he,Measure.map_map hm (add_meas _ _)]
  refine (Measure.map_congr ?_).trans (measurePreserving_snd (μ:=law 1)
    (ν:=Replica.unit)).map_eq
  have hh : ∀ᵐ t ∂Replica.unit, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (valid_ae 1),
    measurePreserving_snd.quasiMeasurePreserving.ae hh] with x hx hu
  change add x.1 1 0 x.2 0 1 = x.2
  rw [add_rev (by decide),hx.refl (by decide),show born x.1 0 = 0 by simp [born],
    max_eq_right hu.1.le,min_eq_right hu.2]

theorem marginal (hi : i<n) (hj : j<n) (h : i ≠ j) :
    MeasurePreserving (fun T => T i j) (law n) Replica.unit := by
  let σ := fun r : ℕ => if r=0 then i else j
  have hh : ∀ r < 2, σ r < n := fun _ _ => by unfold σ; split <;> assumption
  have hg : InjOn σ (Iio 2) := by
    intro r hr s hs
    change r<2 at hr
    change s<2 at hs
    interval_cases r <;> interval_cases s <;> simp [σ,h,h.symm]
  have he := two_paths.comp (sample (by omega : 2 ≤ n) hh hg)
  simpa only [Function.comp_def,pick_at (by decide : 0<2) (by decide : 1<2),σ,
    ite_true,ite_eq_right (by decide : (1:ℕ) ≠ 0)] using he

end
end OddSpin.Tree

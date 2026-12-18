module
public import Profiles.Counting

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}
variable {d₀ : A → Slots T} {u : A → ℝ}

namespace Stock
variable (p q : Stock d₀)

def common : Stock d₀ where
  wt i := min (p.wt i) (q.wt i)
  nn i := le_min (p.nn i) (q.nn i)
  finite := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (le_min (p.nn _) (q.nn _)) (d₀ i).pos.le)
    (fun i => mul_le_mul_of_nonneg_right (min_le_left _ _) (d₀ i).pos.le) p.finite

theorem common_limit {s t : Z → Stock d₀} (hs : Tendsto s L (𝓝 p))
    (ht : Tendsto t L (𝓝 p)) :
    Tendsto (fun z => (s z).common (t z)) L (𝓝 p) := by
  have he (i) : Tendsto (fun z => ((s z).common (t z)).wt i) L (𝓝 (p.wt i)) := by
    have hu := (wt_ct i).continuousAt.tendsto.comp hs
    have hv := (wt_ct i).continuousAt.tendsto.comp ht
    simpa only [min_self,Function.comp_def,common] using hu.min hv
  apply p.tendsto he
  refine tails (fun z => ((s z).common (t z)).weight) (fun z => (s z).weight)
    ?_ (fun i => (he i).mul_const _)
    (fun i => ((wt_ct i).continuousAt.tendsto.comp hs).mul_const _)
    p.weight p.weight (total_ct.continuousAt.tendsto.comp hs)
  intro z i
  rw [abs_of_nonneg (mul_nonneg (((s z).common (t z)).nn _) (d₀ i).pos.le)]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (d₀ i).pos.le

end Stock

theorem identify [Fintype X] [Fintype Y] (a : X → A) (b : Y → A) :
    ∃ (I : Type) (_ : Fintype I) (v : Match a b I),
      ∀ i, count (a ∘ v.left) i = min (count a i) (count b i) := by
  classical
  let s := univ.image a
  let n (i) := min (count a i) (count b i)
  let I := Σ i : s, Fin (n i.val)
  let f : I → A := fun i => i.1.val
  have hf (i) : count f i = n i := by
    have hh : (∑ z, if f z = i then 1 else (0:ℕ)) = n i := by
      rw [Fintype.sum_sigma]
      by_cases h : i ∈ s
      · rw [sum_eq_single (⟨i,h⟩ : s)]
        · simp [f]
        · intro j _ hj
          simp [f,show j.val ≠ i from fun g => hj (Subtype.ext g)]
        · simp
      have he (j : s) : j.val ≠ i := fun e => h (e ▸ j.property)
      have ha := count_zero a (a := i) (by simpa [s] using h)
      simp [f,he,n,ha]
    simpa [count_eq] using hh
  obtain ⟨v⟩ := includes (t := f) (u := a) (fun i => (hf i).trans_le (min_le_left _ _))
  obtain ⟨w⟩ := includes (t := f) (u := b) (fun i => (hf i).trans_le (min_le_right _ _))
  refine ⟨I,inferInstance,⟨v.use,w.use,fun i => (v.same i).trans (w.same i).symm⟩,?_⟩
  change ∀ i, count (a ∘ v.use) i = n i
  rw [show a ∘ v.use = f from funext v.same]
  exact hf

theorem overlap [Fintype I] [Fintype X] [Fintype Y] {s : ℝ} (h : 0 < s) {a : X → A} {b : Y → A}
    (v : Match a b I) (he : ∀ i, count (a ∘ v.left) i = min (count a i) (count b i))
    (d₀ : A → Slots T) :
    (Stock.of d₀ a h).common (Stock.of d₀ b h) = Stock.of d₀ (a ∘ v.left) h := by
  suffices hh : (fun i => min (count a i / s) (count b i / s)) =
      (fun i => count (a ∘ v.left) i / s) by
    unfold Stock.common Stock.of
    congr 1
  funext i
  rw [he,Nat.cast_min,min_div_div_right h.le]

end
end Profiles


module
public import Bethe.Monge
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Channel
open scoped Classical

variable {m : ℕ}

theorem swap_delta (f : Fin m → ℝ → ℝ) (y : Fin m → ℝ) {i j : Fin m} (h : i < j) :
    (∑ a, f a (y (Equiv.swap i j a))) - (∑ a, f a (y a)) =
      f i (y j) + f j (y i) - (f i (y i) + f j (y j)) := by
  rw [← sum_sub_distrib,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (show j ∈ univ.erase i from mem_erase.mpr ⟨h.ne',mem_univ _⟩)]
  have he : ∑ a ∈ (univ.erase i).erase j, (f a (y (Equiv.swap i j a))-f a (y a)) = 0 := by
    apply sum_eq_zero
    intro a ha
    obtain ⟨hj,hi⟩ := mem_erase.mp ha
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1 hj,sub_self]
  rw [he,Equiv.swap_apply_left,Equiv.swap_apply_right]; ring

/-- In a finite list, an increasing-differences score is maximized by
matching like ranks. A linear score breaks ties without distinctness assumptions. -/
theorem rearrange (f : Fin m → ℝ → ℝ) (y : Fin m → ℝ)
    (h : ∀ i j : Fin m, i < j → ∀ k l, y k ≤ y l →
      f i (y l) + f j (y k) ≤ f i (y k) + f j (y l)) (τ : Equiv.Perm (Fin m)) :
    (∑ i, f i (y (τ i))) ≤ ∑ i, f i (y (Tuple.sort y i)) := by
  let H (σ : Equiv.Perm (Fin m)) := ∑ i, f i (y (σ i))
  let T (σ : Equiv.Perm (Fin m)) := ∑ i : Fin m, (i.val:ℝ) * y (σ i)
  obtain ⟨ρ,_,hρ⟩ := exists_max_image univ H univ_nonempty
  obtain ⟨σ,hσ,hmax⟩ := exists_max_image (univ.filter fun σ => H ρ ≤ H σ) T
    ⟨ρ,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have hm := (mem_filter.mp hσ).2
  have hs : y ∘ σ = y ∘ Tuple.sort y := by
    by_contra hn
    obtain ⟨i,j,hij,hji⟩ := Tuple.antitone_pair_of_not_sorted' hn
    let σ' := (Equiv.swap i j).trans σ
    have hd : H σ' - H σ = f i (y (σ j)) + f j (y (σ i)) - (f i (y (σ i)) + f j (y (σ j))) :=
      swap_delta f (y ∘ σ) hij
    have hh : H σ ≤ H σ' := sub_nonneg.mp (hd.symm ▸ sub_nonneg.mpr (h i j hij _ _ hji.le))
    have hb := hmax σ' (mem_filter.mpr ⟨mem_univ _,hm.trans hh⟩)
    have hf : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    have ht : T σ' - T σ = (i.val : ℝ)*y (σ j) + j.val*y (σ i) -
        (i.val*y (σ i) + j.val*y (σ j)) := swap_delta (fun i t => i.val * t) (y ∘ σ) hij
    have hh' := mul_pos (sub_pos.mpr hf) (sub_pos.mpr hji)
    simp only [Function.comp_apply] at hh'
    linarith only [hb,ht,hh']
  refine (hρ τ (mem_univ _)).trans (hm.trans_eq ?_)
  exact sum_congr rfl fun i _ => congrArg (f i) (congrFun hs i)

theorem K_sorted {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) {x y : Fin m → ℝ}
    (hx : ∀ i, UnitProb (x i)) (hy : ∀ i, UnitProb (y i)) (σ : Equiv.Perm (Fin m)) :
    (∑ i, K c w (x i) (y (σ i))) ≤
    ∑ i, K c w (x (Tuple.sort x i)) (y (Tuple.sort y i)) := by
  rw [← Equiv.sum_comp (Tuple.sort x) (fun i => K c w (x i) (y (σ i)))]
  apply rearrange (fun i => K c w (x (Tuple.sort x i))) y _ ((Tuple.sort x).trans σ)
  intro i j hij k l hkl
  exact K_monge hc hw (hx _) (hy _) (hx _) (hy _) (Tuple.monotone_sort x hij.le) hkl

end
end Bethe

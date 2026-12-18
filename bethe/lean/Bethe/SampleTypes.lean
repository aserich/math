module
public import Bethe.Frequencies

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


namespace Rounding
variable {I : Type} [Fintype I]

theorem multiply (n : I → ℕ) {M : Type*} [CommSemiring M] (f : I → M) :
    (∑ z : Σ i, Fin (n i), f z.1) = ∑ i, (n i : M)*f i := by
  simp only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem replicate (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (a : J → I),
      (∀ f g : I → ℕ, (∑ i, p i * f i) = (∑ i, p i * g i) →
        (∑ j, f (a j)) = ∑ j, g (a j)) ∧
      ∀ f : I → ℝ, (∀ i, |f i| ≤ 1) →
        |(∑ j, f (a j)) / (Fintype.card J:ℝ) - ∑ i, p i*f i| < δ := by
  obtain ⟨n,hn,hp',he⟩ := counts p hp hs hd
  let J := Σ i, Fin (n i)
  have hc : Fintype.card J = ∑ i, n i := by simp [J,Fintype.card_sigma]
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ hn)
  refine ⟨J,inferInstance,hJ,fun j => j.1,fun f g h => ?_,fun f hf => ?_⟩
  · simpa only [multiply,Nat.cast_id] using
      (show (∑ j : J, f j.1) = ∑ j : J, g j.1 from by
        rw [multiply,multiply];simp only [Nat.cast_id];exact hp' f g h)
  rw [multiply,hc,Nat.cast_sum,Finset.sum_div,← sum_sub_distrib]
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))) he
  rw [mul_div_right_comm,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

end Rounding

namespace Tree
variable {T : Tree} {d r : ℕ} {P : Paint} {δ : ℝ}

def Models (T : Tree) (P : Paint) (r : ℕ) (δ : ℝ) {I : Type} [Fintype I] (v : I → T.V) :=
  (∀ f g : T.V → ℕ, T.Known P r f → T.Known P r g →
    (∫ x, (f x:ℝ) ∂T.μ) = (∫ x, (g x:ℝ) ∂T.μ) →
      (∑ j, f (v j)) = ∑ j, g (v j)) ∧
  (∀ f : T.V → ℝ, T.Known P r f → (∀ x, |f x| ≤ 1) →
    |(∑ j, f (v j)) / (Fintype.card I:ℝ) - ∫ x, f x ∂T.μ| < δ)

theorem sample (P : Paint) (r : ℕ) (h : T.Cap d) (hd : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (v : J → T.V), T.Models P r δ v := by
  let I := Set.range (T.code P r)
  have hi : I.Finite := (finite_palette P d r).subset (by
    rintro _ ⟨v,rfl⟩;exact T.in_palette P h _ _)
  let _ : Fintype I := hi.fintype
  let lift (v : T.V) : I := ⟨_,Set.mem_range_self v⟩
  have hm : Measurable lift := (T.mcode P r).subtype_mk
  let choose (i : I) := i.property.choose
  have he (v : T.V) : T.code P r (choose (lift v)) = T.code P r v := (lift v).property.choose_spec
  let p (i : I) := (T.μ.map lift).real {i}
  have hh (f : T.V → ℝ) (hf : T.Known P r f) :
      ∑ i, p i * f (choose i) = ∫ v, f v ∂T.μ := by
    have hi : Integrable (fun i => f (choose i)) (T.μ.map lift) :=
      Integrable.of_finite
    have hk := integral_map hm.aemeasurable hi.aestronglyMeasurable
    rw [integral_fintype hi] at hk
    refine hk.trans (integral_congr_ae (Eventually.of_forall (fun v => hf _ _ (he v))))
  have hs : ∑ i, p i = 1 := by
    simpa using hh (fun _ => 1) (fun _ _ _ => rfl)
  obtain ⟨J,fJ,nJ,a,ha,hδ⟩ := Rounding.replicate p (fun _ => measureReal_nonneg) hs hd
  refine ⟨J,fJ,nJ,choose ∘ a,?_,?_⟩
  · intro f g hf hg hfg
    apply ha (fun i => f (choose i)) (fun i => g (choose i))
    rw [hh (fun x => (f x:ℝ)) (fun v u e => congrArg Nat.cast (hf v u e)),
      hh (fun x => (g x:ℝ)) (fun v u e => congrArg Nat.cast (hg v u e)),hfg]
  intro f hf h₁
  rw [← hh f hf]
  exact hδ (fun i => f (choose i)) (fun _ => h₁ _)

end Tree
end
end Bethe

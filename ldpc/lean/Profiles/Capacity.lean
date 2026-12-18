module
public import Profiles.Deck

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}

variable [Fintype X] [Fintype Y] {t : X → T} {u : Y → T}

def count (t : X → T) (a : T) : ℕ := Nat.card {x // t x = a}

theorem count_eq [DecidableEq T] (t : X → T) (a : T) :
    count t a = #{x | t x = a} := by
  rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem count_zero (t : X → T) {a} (h : a ∉ Set.range t) : count t a = 0 := by
  classical
  have he : ∀ i, t i ≠ a := fun i e => h ⟨i,e⟩
  simp [count_eq,he]

theorem count_of_eq {e : X ≃ Y} (h : ∀ i, u (e i) = t i) (a : T) :
    count u a = count t a := by
  classical
  simp only [count_eq]
  exact card_bij' (fun y _ => e.symm y) (fun x _ => e x)
    (fun y hy => by simpa [← h] using hy)
    (fun x hx => by simpa [h] using hx)
    (fun _ _ => e.apply_symm_apply _) (fun _ _ => e.symm_apply_apply _)

theorem weighted (t : X → T) (f : T → ℝ) :
    HasSum (fun a => (count t a : ℝ) * f a) (∑ i, f (t i)) := by
  classical
  suffices he : (∑ a ∈ univ.image t, (count t a : ℝ) * f a) = ∑ i, f (t i) by
    rw [← he]
    apply hasSum_sum_of_ne_finset_zero
    intro a hn
    have hg : a ∉ Set.range t := by simpa using hn
    simp [count_zero t hg]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image t) (g := t)
    (fun i _ => mem_image_of_mem _ (mem_univ i)) (fun i => f (t i))]
  refine sum_congr rfl fun a _ => ?_
  rw [count_eq]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2.symm

theorem includes (h : ∀ a, count t a ≤ count u a) : Nonempty (Includes t u) := by
  classical
  have hp (a : T) : Nonempty ({x // t x = a} ↪ {y // u y = a}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [count,Nat.card_eq_fintype_card] using h a)
  let g (a : T) := (hp a).some
  let f : X → Y := fun x => (g (t x) ⟨x,rfl⟩).val
  have he (x) : u (f x) = t x := (g (t x) ⟨x,rfl⟩).property
  refine ⟨⟨⟨f,?_⟩,he⟩⟩
  intro i j hij
  have e : t i = t j := (he _).symm.trans ((congrArg u hij).trans (he _))
  have hs : ∀ i j (a) (h : t i = a) (h' : t j = a), f i = f j → i = j := by
    intro x y a p q hxy
    have hl (z) (b : T) (hz : t z = b) : (g b ⟨z,hz⟩).val = f z := by cases hz; rfl
    exact congrArg Subtype.val ((g a).injective (Subtype.ext
      ((hl x a p).trans (hxy.trans (hl y a q).symm))))
  exact hs i j _ e rfl hij

theorem includes_extension {r : I → X} {s : I → Y} [Fintype I]
    (h : ∀ a, count t a ≤ count u a)
    (hr : Function.Injective r) (hs : Function.Injective s) (he : ∀ i, u (s i) = t (r i)) :
    ∃ f : Includes t u, ∀ i, f.use (r i) = s i := by
  obtain ⟨f⟩ := includes h
  obtain ⟨e,g⟩ := fill u (f.use.injective.comp hr) hs fun i => (f.same _).trans (he i).symm
  exact ⟨⟨f.use.trans e.val.toEmbedding,fun i => (keeps e _).trans (f.same i)⟩,g⟩

theorem labels_equiv (h : count t = count u) : ∃ e : X ≃ Y, ∀ i, u (e i) = t i := by
  obtain ⟨f⟩ := includes (t := t) (u := u) fun a => (congrFun h a).le
  obtain ⟨g⟩ := includes (t := u) (u := t) fun a => (congrFun h a).ge
  have hc := le_antisymm (Fintype.card_le_of_injective _ f.use.injective)
    (Fintype.card_le_of_injective _ g.use.injective)
  exact ⟨Equiv.ofBijective f.use ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f.use.injective,hc⟩),f.same⟩

end
end Profiles


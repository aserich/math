module
public import Sockets.Fresh

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y I : Type} [Fintype I] [DecidableEq I] [Fintype X] {u : I → Dist X}
  {a b d c C : ℝ} {i j : I}

variable [DecidableEq X] {t : X → Y} {s w : I → X} {P : X → Prop}

/- Extend a partial injection by at most one transposition per index.
    The quantitative clause is used when the inserted sockets hit a row twice. -/
omit [Fintype X] in
theorem placement (hs : Function.Injective s) (hw : Function.Injective w)
    (ht : ∀ i, t (s i) = t (w i)) (hp : ∀ i, P (s i)) (hr : ∀ i, P (w i)) :
    ∃ e : Deck t, (∀ i, e.val (s i) = w i) ∧ (∀ x, ¬ P x → e.val x = x) ∧
      ∀ (f : Deck t → ℝ) (C : ℝ), SwapBound f C →
        ∀ g, |f (e*g) - f g| ≤ Fintype.card I * C := by
  suffices hh : ∀ A : Finset I, ∃ e : Deck t, (∀ i ∈ A, e.val (s i) = w i) ∧
      (∀ x, ¬ P x → e.val x = x) ∧ ∀ (f : Deck t → ℝ) (C : ℝ), SwapBound f C →
        ∀ g, |f (e*g) - f g| ≤ A.card * C by
    obtain ⟨e,he,hf,hc⟩ := hh univ
    exact ⟨_,fun i => he i (mem_univ i),hf,by simpa only [card_univ] using hc⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun _ _ => rfl,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨e,he,hf,hc⟩ := ih
    have hu := (keeps e (s i)).trans (ht i)
    refine ⟨trade hu * e,?_,?_,?_⟩
    · intro j hj
      rw [deck_mul]
      rcases mem_insert.mp hj with rfl|hj
      · exact trade_first _
      have hn : j ≠ i := fun h => hi (h ▸ hj)
      rw [trade_off hu (fun h => hn (hs (e.val.injective h)))
        (by rw [he j hj];exact hw.ne hn),he j hj]
    · intro x hx
      have hh := hf x hx
      rw [deck_mul,trade_off (z := e.val x) hu (fun h => hx ((e.val.injective h).symm ▸ hp i))
        (fun h => hx ((hh.symm.trans h).symm ▸ hr i)),hh]
    intro f C h g
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm ((A.card:ℝ)*C),mul_assoc]
    refine (abs_sub_le _ (f (e*g)) _).trans (add_le_add ?_ (hc f C h g))
    simpa only [one_mul] using h 1 (e*g) _ _ hu

theorem independent_positions (hs : Function.Injective s) (hp : ∀ i, P (s i))
    (ht : ∀ i x, u i x ≠ 0 → P x ∧ t x = t (s i)) (ha : 0 ≤ a)
    (hu : ∀ i x, u i x ≤ a) (hc : 0 ≤ C)
    (G : Deck t → (I → X) → ℝ) (hG : ∀ e v, |G e v| ≤ C)
    (hm : ∀ e σ : Deck t, (∀ x, ¬ P x → σ.val x = x) → ∀ v, G (e*σ) v = G e v) :
    |(shuffle t).E (fun e => G e (e.val ∘ s)) -
      (shuffle t).E (fun e => (joint u).E (fun w => G e (e.val ∘ w)))| ≤
      2*C * (Fintype.card I * (Fintype.card I*a)) := by
  let f := fun _ : I → X => (shuffle t).E fun e => G e (e.val ∘ s)
  let g := fun w : I → X => (shuffle t).E fun e => G e (e.val ∘ w)
  have he (w : I → X) (hw : joint u w ≠ 0) (hi : Function.Injective (id ∘ w))
      (_ : ∀ _i : I, ¬ False) : f w = g w := by
    have h (i) := ht i _ (joint_supported hw i)
    obtain ⟨σ,hσ,hp',_⟩ := placement hs (show Function.Injective w from hi)
      (fun i => (h i).2.symm) hp (fun i => (h i).1)
    refine (mean_right σ (fun e => G e (e.val ∘ s))).symm.trans ?_
    exact (shuffle t).eq fun e => by
      rw [hm e σ hp',show (e*σ).val ∘ s = e.val ∘ w from funext fun i => congrArg e.val (hσ i)]
  have hh (i : I) (y : X) : (u i).E (fun x => if id x = y then 1 else 0) ≤ a := by
    simpa [Dist.E,mul_ite] using hu i y
  have hb (w) (_ : joint u w ≠ 0) : |f w - g w| ≤ 2*C :=
    (abs_sub _ _).trans ((add_le_add ((shuffle t).abs_bound fun e => hG e (e.val ∘ s))
      ((shuffle t).abs_bound fun e => hG e (e.val ∘ w))).trans_eq (two_mul _).symm)
  have hv := on_fresh u id (fun _ _ => False) ha (le_refl 0) (by positivity) hh
    (fun _ => by simp) he hb
  rw [Dist.swap]
  simpa only [f,g,Dist.const,zero_add] using hv
end
end Sockets


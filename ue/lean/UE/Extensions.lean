module
public import UE.Fresh

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}

def surplus (A : Type) [Fintype A] (n l : ℕ) :=
  exp (-baseline A n l)

omit [DecidableEq A] [Nonempty V] in
theorem extensions (S : Finset V) (z : V → A) (F : (V → A) → Prop)
    (h : ∀ w, (∀ i ∈ S, z i = w i) → F w) :
    exp (baseline A (Fintype.card V) S.card) ≤ ∑ w, mask (F w) := by
  classical
  let f (u : ↥(Sᶜ : Finset V) → A) (v : V) :=
    if h : v ∈ (Sᶜ:Finset V) then u ⟨v,h⟩ else z v
  have hf (u) : F (f u) := h _ (fun i hi => by simp [f,hi])
  have hi : Function.Injective (fun u => (⟨f u,hf u⟩ : Subtype F)) := by
    intro u v he
    have hu : f u = f v := congrArg Subtype.val he
    ext i
    simpa only [f,dite_eq_left i.property] using congrFun hu i.val
  rw [mask_count]
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_coe,card_compl] at hc
  rw [baseline,← Nat.cast_sub (card_le_univ _),exp_nat_mul,exp_log (by positivity)]
  exact_mod_cast hc

def escapes (W : Rules A M k) (t : ℝ) (S : Finset V)
    (X : Sample V M m k) (Y : Sample V M l k) (z : V → A) :=
  within W S X z ∧ ¬closeTo W t S z ∧ within W S Y z

omit [Nonempty V] in
theorem fails_prefix (W : Rules A M k) (X : Sample V M m k) (Y : Sample V M l k)
    (hs : p*Fintype.card V ≤ (S.card:ℝ)) :
    mask (¬rigid W p t (join X Y)) * exp (baseline A (Fintype.card V) S.card) ≤
      ∑ z, mask (escapes W t S X Y z) := by
  by_cases h : rigid W p t (join X Y)
  · rw [drop (not_not.mpr h),zero_mul]
    exact sum_nonneg fun _ _ => mask_nn _
  rw [keep h,one_mul]
  have hn : ¬∀ z, solves W (join X Y) z → closeTo W t S z := fun hu => h ⟨S,hs,hu⟩
  push Not at hn
  obtain ⟨z,hz,hf⟩ := hn
  have hv := solve_join (S := S) X Y z hz
  exact extensions S z _ fun w hw =>
    ⟨within_eq hw X hv.1,fun h => hf (close_eq (fun i hi => (hw i hi).symm) h),
      within_eq hw Y hv.2⟩

def localCount (W : Rules A M k) (S : Finset V) (X : Sample V M m k) :=
  ∑ z : V → A, mask (within W S X z)

theorem fails_estimate (h : FailsTest W p t a) (hs : p*Fintype.card V ≤ (S.card:ℝ))
    (X : Sample V M m k) (l : ℕ) :
    chance (game W V l) (fun Y => ¬rigid W p t (join X Y)) ≤
      localCount W S X * exp (-(a*l)-baseline A (Fintype.card V) S.card) := by
  have hh (z : V → A) :
      chance (game W V l) (fun Y => escapes W t S X Y z) ≤
        mask (within W S X z)*exp (-(a*l)) := by
    simp only [chance,escapes,mask_and,Dist.left]
    refine mul_le_mul_of_nonneg_left ?_ (mask_nn _)
    by_cases hz : closeTo W t S z
    · rw [drop (not_not.mpr hz),zero_mul]
      exact (exp_pos _).le
    rw [keep hz,one_mul]
    exact h S z hs hz l
  unfold localCount
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),chance,← Dist.right]
  refine ((game W V l).mono (fun Y => fails_prefix W X Y hs)).trans ?_
  rw [Dist.sum _ univ (fun Y z => mask (escapes W t S X Y z)),Finset.sum_mul]
  exact sum_le_sum fun z _ => hh z

end
end UE


module
public import OddSpin.EvenTerms

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Factoring the two marks in a signed insertion -/

open Set
variable {X Y : Type} {ms : List ℝ} {n k : ℕ} {T : Shape} {A : Team}
  {F G : Observable} {c : ℝ}

lemma coef_sub (h : Known ms F) (g : Known ms G) (hs : smallSet n A) (T : Shape) (j : ℕ) :
    coef (fun n A T => F n A T - G n A T) j n A T =
      coef F j n A T - coef G j n A T := by
  induction j generalizing n A T with
  | zero => rfl
  | succ j ih =>
    simp only [coef]
    rw [← mul_sub,← step_sub (h.coef j) (g.coef j) hs T]
    congr 1
    unfold step
    rw [show coef (fun n A T => F n A T - G n A T) j (n+1) (insert n A) =
      (fun U => coef F j (n+1) (insert n A) U - coef G j (n+1) (insert n A) U)
      from funext (ih (insert_small hs))]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i hi => ih (oldSmall hs hi) T)

lemma coef_weight (h : ∀ n A T, smallSet n A → Valid n T →
    G n A T = c^A.card * F n A T) (j : ℕ) (hs : smallSet n A) (ht : Valid n T) :
    coef G j n A T = c^(A.card+j) * coef F j n A T := by
  induction j generalizing n A T with
  | zero => exact h _ _ _ hs ht
  | succ j ih =>
    have h₁ : (∑ i ∈ Finset.range n \ A, coef G j n (insert i A) T) =
        c^(A.card+(j+1)) * ∑ i ∈ Finset.range n \ A, coef F j n (insert i A) T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (oldSmall hs hi) ht,Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,
        show A.card+1+j = A.card+(j+1) by omega]
    have h₂ : fresh n T (coef G j (n+1) (insert n A)) =
        c^(A.card+(j+1)) * fresh n T (coef F j (n+1) (insert n A)) := by
      rw [← fresh_scale]
      refine fresh_congr fun i _ t hu => ?_
      rw [ih (insert_small hs) (ht.add_valid i hu),new_card hs,show A.card+1+j = A.card+(j+1) by omega]
    simp only [coef,step,h₁,h₂]
    ring

lemma obs_weight (x : Tower X ms) (hm : Allowed ms) (v : X → ℝ) (f : ℕ → X → ℝ)
    (c : ℝ) (hs : smallSet n A) (h : Valid n T) :
    obs x (fun a => c*v a) f n A T = c^A.card * obs x v f n A T := by
  let w := fun i => if i ∈ A then c else 1
  have he : marked f A (fun a => c*v a) = fun i z => w i * marked f A v i z := by
    funext i z
    by_cases hi : i ∈ A <;> simp [marked,w,hi,mul_assoc]
  have hg : (Finset.range n).filter (· ∈ A) = A := by
    ext i; exact Finset.mem_filter.trans
      ⟨And.right,fun hi => ⟨Finset.mem_range.mpr (hs i hi),hi⟩⟩
  rw [obs,he,test_scalar x hm h (range_small n)]
  unfold w
  rw [← Finset.prod_filter,hg,Finset.prod_const]
  rfl

def old (k : ℕ) (f : X → ℝ) (i : ℕ) (a : X) := if i < k then f a else 1

def joint (x : Tower X ms) (y : Tower Y ms) : Tower (X × Y) ms :=
  link Prod.mk x y

def mixed (x : Tower X ms) (σ : X → ℝ) (y : Tower Y ms) (v : Y → ℝ) (k : ℕ) :=
  obs (joint x y) (fun z => σ z.1 * v z.2) (old k (fun z => σ z.1))

def stamped (y : Tower Y ms) (v : Y → ℝ) := obs y v (fun _ _ => 1)

lemma mixed_eq (x : Tower X ms) (σ : X → ℝ) (y : Tower Y ms) (v : Y → ℝ)
    (k n : ℕ) (A : Team) (T : Shape) :
    mixed x σ y v k n A T = obs x σ (old k σ) n A T * stamped y v n A T := by
  apply test_link x y Prod.mk
  intro i _ a b
  by_cases h : i ∈ A <;> simp [marked, h, old, mul_assoc, mul_comm (v b) (σ a)]


end
end OddSpin.Layer

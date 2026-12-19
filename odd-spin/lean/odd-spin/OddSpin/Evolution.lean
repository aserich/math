module
public import OddSpin.Marks

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The independent-insertion expansion at every prescribed tree -/

open Set
variable {n k : ℕ} {T : Shape} {A : Team} {t : ℝ}
  {X : Type} {ms : List ℝ} {D : X → ℝ} {F : ℕ → X → ℝ}

lemma empty_score (x : Tower X ms) : score x (fun _ => 0) = 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [score,ih,free,norm]

lemma change_zero (x : Tower X ms) (T : Shape) (A : Team) (F : ℕ → X → ℝ) :
    test (changed x (fun _ => 0)) T A F = test x T A F := by
  induction ms generalizing A with
  | nil => rfl
  | cons m ms ih => simp [changed,test,empty_score,weighted_eq,norm,ih]

lemma move_zero (x : Tower X ms) (D : X → ℝ) (F : ℕ → X → ℝ) :
    move x D F 0 = obs x D F := by
  funext n A T
  have h : weight D 0 = D := by ext; simp [weight]
  have h0 : increment D 0 = (fun _ => 0) := by ext; simp [increment]
  simp [move,obs,h,h0,change_zero]

lemma move_bd (x : Tower X ms) (hd : ∀ a, |D a| ≤ 1)
    (hf : ∀ i a, |F i a| ≤ 1) (hm : Allowed ms)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (hs : smallSet n A) (h : Valid n T) :
    |move x D F t n A T| ≤ 2^A.card := by
  let b := fun i => if i ∈ A then (2:ℝ) else 1
  refine (test_le _ hm h (range_small n) b ?_).trans ?_
  · intro i _ z
    by_cases hi : i ∈ A
    · simp only [b,marked,hi,ite_true,abs_mul]
      exact (mul_le_mul (wt_bd hd ht z) (hf i z) (abs_nonneg _) (by norm_num)).trans_eq
        (mul_one _)
    simpa [marked,hi,b] using hf i z
  · have he : (Finset.range n).filter (· ∈ A) = A := by
      ext i
      exact Finset.mem_filter.trans
        ⟨And.right,fun hi => ⟨Finset.mem_range.mpr (hs i hi),hi⟩⟩
    unfold b
    rw [← Finset.prod_filter,he,Finset.prod_const]

theorem evolves (x : Tower X ms) (hm : Levels 0 ms)
    (hd : ∀ a, |D a| ≤ 1) (hf : ∀ i a, |F i a| ≤ 1)
    (hk : 0<k) (he : ∀ i, k ≤ i → ∀ a, F i a = 1) : Evolves ms k (move x D F) := by
  refine ⟨fun t => obs_known (changed x (increment D t)) (weight D t) F,fun _ ht _ _ _ hs _ h => move_bd x hd hf hm.ok ht hs h.toValid,?_⟩
  intro t ht n hn A _ T h
  have hl := hk.trans_le hn
  have hr := testD x h le_rfl hm (group_root h.toValid hl)
    (V:=increment D) (incD hd ht) (F:=fun s => marked F A (weight D s))
    (g:=markDrift F A (weight D t)) (markD hd ht F A)
  rw [velocity,zero_mul,zero_mul,sub_zero,bulk_mark _ _ _ _ h.toValid hm.ok,
    extra_root _ _ _ _ h.toValid hl (he _ hn)] at hr
  exact hr

theorem expand (x : Tower X ms) (hm : Levels 0 ms)
    (hd : ∀ a, |D a| ≤ 1) (hf : ∀ i a, |F i a| ≤ 1)
    (hk : 0<k) (he : ∀ i, k ≤ i → ∀ a, F i a = 1)
    (ht : t ∈ Ico (0:ℝ) (1/8)) (h : Good k T) :
    HasSum (fun i => t^i * coef (obs x D F) i k ∅ T)
      (test (changed x (increment D t)) T (Finset.range k) F) := by
  have hr := series (evolves x hm hd hf hk he) ht le_rfl
    (show smallSet k ∅ by simp [smallSet]) h
  rw [move_zero] at hr
  have hf' : marked F ∅ (weight D t) = F := by ext; simp [marked]
  simpa [move,obs,hf'] using hr


end
end OddSpin.Layer

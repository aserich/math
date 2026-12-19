module
public import OddSpin.TreeTaylor

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Cancelling derivatives on previously marked paths -/

open Set
variable {n k : ℕ} {T : Shape} {A : Team} {t : ℝ}
  {X : Type} {ms : List ℝ} {D : X → ℝ} {F : ℕ → X → ℝ}

def increment (D : X → ℝ) (t : ℝ) (a : X) := Real.log (1+t*D a)
def weight (D : X → ℝ) (t : ℝ) (a : X) := D a / (1+t*D a)

def marked (F : ℕ → X → ℝ) (A : Team) (v : X → ℝ) (i : ℕ) (a : X) :=
  if i ∈ A then v a * F i a else F i a

def obs (x : Tower X ms) (v : X → ℝ) (F : ℕ → X → ℝ) : Observable :=
  fun n A T => test x T (Finset.range n) (marked F A v)

def move (x : Tower X ms) (D : X → ℝ) (F : ℕ → X → ℝ) (t : ℝ) : Observable :=
  obs (changed x (increment D t)) (weight D t) F

lemma obs_known (x : Tower X ms) (v : X → ℝ) (F : ℕ → X → ℝ) : Known ms (obs x v F) :=
  fun n _ _ => test_reads x _ (range_small n)

lemma slack (hd : ∀ a, |D a| ≤ 1) (ht : t ∈ Icc (0:ℝ) (1/2)) (a : X) :
    1/2 ≤ 1+t*D a := by nlinarith [ht.1,ht.2,(abs_le.mp (hd a)).1]

lemma wt_bd (hd : ∀ a, |D a| ≤ 1) (ht : t ∈ Icc (0:ℝ) (1/2)) (a : X) :
    |weight D t a| ≤ 2 := by
  have h := slack hd ht a
  rw [weight,abs_div,abs_of_pos (by linarith : 0 < 1+t*D a),div_le_iff₀ (by linarith)]
  linarith [hd a]

lemma incD (hd : ∀ a, |D a| ≤ 1) (ht : t ∈ Icc (0:ℝ) (1/2)) (a : X) :
    HasDerivAt (fun s => increment D s a) (weight D t a) t := by
  have h := slack hd ht a
  simpa [increment,weight] using (((hasDerivAt_id' t).mul_const (D a)).const_add 1).log
    (by linarith : (1+t*D a:ℝ) ≠ 0)

def markDrift (F : ℕ → X → ℝ) (A : Team) (v : X → ℝ) (i : ℕ) (a : X) :=
  if i ∈ A then -(v a * (v a * F i a)) else 0

lemma markD (hd : ∀ a, |D a| ≤ 1) (ht : t ∈ Icc (0:ℝ) (1/2))
    (F : ℕ → X → ℝ) (A : Team) (i : ℕ) (a : X) :
    HasDerivAt (fun s => marked F A (weight D s) i a) (markDrift F A (weight D t) i a) t := by
  by_cases hi : i ∈ A
  · have h := slack hd ht a
    simp only [marked,markDrift,hi,ite_true,weight]
    convert ((hasDerivAt_const t (D a)).div (((hasDerivAt_id' t).mul_const (D a)).const_add 1)
      (by linarith : 1+t*D a ≠ 0)).mul_const (F i a) using 1
    have hp : 0 < 1+t*D a := by linarith
    field_simp; ring
  simp only [marked,markDrift,hi,ite_false]
  exact hasDerivAt_const _ _

lemma mark_insert (F : ℕ → X → ℝ) (v : X → ℝ) (A : Team) (i : ℕ) :
    marked F (insert i A) v = Function.update (marked F A v) i (fun a => v a * F i a) := by
  funext j a
  by_cases hj : j=i
  · simp [hj,marked]
  simp [marked,hj]

lemma bulk_mark (x : Tower X ms) (F : ℕ → X → ℝ) (v : X → ℝ) (A : Team)
    (h : Valid n T) (hm : Allowed ms) :
    bulk x T (Finset.range n) (marked F A v) (fun i a =>
      markDrift F A v i a + v a * marked F A v i a) =
      ∑ i ∈ Finset.range n \ A, obs x v F n (insert i A) T := by
  unfold bulk
  rw [Finset.sdiff_eq_filter,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases ha : i ∈ A
  · simpa [ha,marked,markDrift] using
      test_zero x (marked F A v) h hm (range_small n) hi
  simp only [markDrift,marked,obs,ha,not_false_eq_true,ite_true,ite_false,zero_add]
  exact congrArg (test x T (Finset.range n)) (mark_insert F v A i).symm

lemma extra_root (x : Tower X ms) (F : ℕ → X → ℝ) (v : X → ℝ) (A : Team)
    (h : Valid n T) (hn : 0<n) (hf : ∀ a, F n a = 1) :
    extra x n T 0 (Finset.range n) (marked F A v) v =
      fresh n T (obs x v F (n+1) (insert n A)) := by
  apply fresh_congr
  intro i hi t ht
  have hj : joins n (add T n i t) 0 (Finset.range n) :=
    ⟨0,Finset.mem_range.mpr hn,(h.add_valid i ht).nn _ _⟩
  simp [extension,obs,mark_insert,hf,hj,Finset.range_add_one]


end
end OddSpin.Layer

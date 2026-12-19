module
public import OddSpin.LabelSet

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Signed couplings: the response and its expansion -/

open Set
variable {X Y : Type} {ms : List ℝ} {D σ : X → ℝ} {v : Y → ℝ}
  {n k : ℕ} {T : Shape} {t : ℝ}

def response (x : Tower X ms) (D σ : X → ℝ) (t : ℝ) (k : ℕ) (T : Shape) :=
  (moment (changed x (increment D t)) σ k T +
    moment (changed x (increment (fun z => -D z) t)) σ k T) / 2

lemma signed_response (x : Tower X ms) (hm : Levels 0 ms)
    (hd : ∀ a, |D a| ≤ 1) (hf : ∀ a, |σ a| ≤ 1) (hk : 0<k)
    (ht : t ∈ Ico (0:ℝ) (1/8)) (h : Good k T) :
    HasSum (fun i : ℕ => (t^2)^i * coef (obs x D (old k σ)) (2*i) k ∅ T)
      (response x D σ t k T) := by
  have he (i : ℕ) (hi : k ≤ i) (a : X) : old k σ i a = 1 := ite_eq_right (not_lt.mpr hi)
  have ha (v : X → ℝ) (hv : ∀ a, |v a| ≤ 1) :
      HasSum (fun i : ℕ => t^i * coef (obs x v (old k σ)) i k ∅ T)
        (moment (changed x (increment v t)) σ k T) := by
    have hh := expand x hm hv (old_le hf k) hk he ht h
    rwa [agree_test _ _ (g:=fun _ => σ) (fun i hi a => show old k σ i a = σ a from
      ite_eq_left (Finset.mem_range.mp hi))] at hh
  have hn (i : ℕ) :
      coef (obs x (fun a => -D a) (old k σ)) i k ∅ T =
      (-1:ℝ)^i * coef (obs x D (old k σ)) i k ∅ T := by
    have hh := coef_weight (F:=obs x D (old k σ))
      (G:=obs x (fun a => -1 * D a) (old k σ)) (c:=-1)
      (fun _ _ _ hs hh => obs_weight x hm.ok D _ _ hs hh) i
      (show smallSet k ∅ by simp [smallSet]) h.toValid
    simpa using hh
  refine HasSum.congr_fun (pair_sum (((ha D hd).add (ha (fun a => -D a) (by simpa))).div_const 2)) ?_
  intro i
  simp only [hn,pow_succ,pow_mul]
  ring

def addMark (x : Tower X ms) (σ : X → ℝ) (y : Tower Y ms) (v : Y → ℝ) (t : ℝ)
    (k : ℕ) (T : Shape) :=
  response (joint x y) (fun z => σ z.1 * v z.2) (fun z => σ z.1) t k T - moment x σ k T

lemma mixed_zero (x : Tower X ms) (σ : X → ℝ) (y : Tower Y ms) (v : Y → ℝ)
    (k : ℕ) (T : Shape) :
    mixed x σ y v k k ∅ T = moment x σ k T := by
  rw [mixed_eq,show stamped y v k ∅ T = 1 from ?_,mul_one]
  · exact agree_test _ _ fun i hi a => by simp [marked,old,Finset.mem_range.mp hi]
  have he : marked (fun (_ : ℕ) (_ : Y) => 1) ∅ v = fun _ _ => 1 := by ext; simp [marked]
  simp [stamped,obs,he,test_one]

lemma start_tail {f : ℕ → ℝ} {s d : ℝ} (h : HasSum f s) (h₀ : f 0 = d) :
    HasSum (fun i => f (i+1)) (s-d) := by
  rw [hasSum_nat_add_iff (f:=f) 1,Finset.sum_range_one,h₀,sub_add_cancel]
  exact h


lemma signed_full (x : Tower X ms) (y : Tower Y ms) (hm : Levels 0 ms)
    (hf : ∀ a, |σ a| ≤ 1) (hv : ∀ a, |v a| ≤ 1) (hk : 0<k)
    (ht : t ∈ Ico (0:ℝ) (1/8)) (h : Good k T) :
    HasSum (fun i : ℕ => (t^2)^i * coef (mixed x σ y v k) (2*i) k ∅ T)
      (response (joint x y) (fun z => σ z.1*v z.2) (fun z => σ z.1) t k T) := by
  have hz : ∀ z : X × Y, |σ z.1 * v z.2| ≤ 1 := by
    intro z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hv _)
  exact @signed_response (X × Y) ms (fun z => σ z.1*v z.2) (fun z => σ z.1) k T t
    (joint x y) hm hz (fun z => hf z.1) hk ht h

lemma signed_mixed (x : Tower X ms) (y : Tower Y ms) (hm : Levels 0 ms)
    (hf : ∀ a, |σ a| ≤ 1) (hv : ∀ a, |v a| ≤ 1) (hk : 0<k)
    (ht : t ∈ Ico (0:ℝ) (1/8)) (h : Good k T) :
    HasSum (fun i : ℕ => (t^2)^(i+1) * coef (mixed x σ y v k) (2*(i+1)) k ∅ T)
      (addMark x σ y v t k T) := by

  exact start_tail (f:=fun i => (t^2)^i * coef (mixed x σ y v k) (2*i) k ∅ T)
    (signed_full x y hm hf hv hk ht h)
    (by rw [pow_zero,one_mul]; exact mixed_zero x σ y v k T)

lemma mixed_bound (x : Tower X ms) (y : Tower Y ms)
    (hf : ∀ a, |σ a| ≤ 1) (hv : ∀ a, |v a| ≤ 1)
    (k n : ℕ) (A : Team) (T : Shape) : |mixed x σ y v k n A T| ≤ 1 := by
  rw [mixed_eq,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (obs_le x hf (old_le hf k) n A T)).trans
    (obs_le y hv (by simp) n A T)


end
end OddSpin.Layer

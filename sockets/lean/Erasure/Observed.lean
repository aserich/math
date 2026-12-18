module
public import Erasure.Secants

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

def freeCount (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) : ℝ :=
  ∑ j : Fin n × Fin d, if freeBit v w σ s j then (1:ℝ) else 0

def leverage (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) := ∑ j, additional v w σ s j

theorem expected_free (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (h : ε ∈ Probability) :
    (eraseMask h n d).E (freeCount v w σ) = ε * (eraseMask h n d).E (leverage v w σ) := by
  let p := eraseMask h n d
  let F := fun s i => if freeBit v w σ s i then (1:ℝ) else 0
  let G := fun s i => additional v w σ s i
  have he (j) (s : Mask n d) : F s j = if s j then G s j else 0 := by
    by_cases hj : s j = true
    · simp only [F,G,additional,ite_eq_left hj]
      rw [← hj,Function.update_eq_self]
    simp [F,hj,show ¬ freeBit v w σ s j from fun h => hj (free_erased h)]
  change p.E (fun s => ∑ j, F s j) = ε * p.E (fun s => ∑ j, G s j)
  rw [p.sum univ F,p.sum univ G,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [he]
  refine mask_one h (fun _ => coin h) (fun s => G s j) j rfl ?_
  intro s b
  simp [G,additional]

theorem mask_secant (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (ha : a ∈ Probability) (hb : b ∈ Probability) (hu : a ≤ b) :
    let A := eraseMask ha n d
    let B := eraseMask hb n d
    let N := nullity v w σ
    (b-a)*A.E (leverage v w σ) ≤ B.E N - A.E N ∧
    B.E N - A.E N ≤ (b-a)*B.E (leverage v w σ) := by
  have hs (i) : step (nullity v w σ) i = fun s => additional v w σ s i :=
    funext fun s => increment v w σ s i
  have hh := squeeze_F (F := nullity v w σ) ha hb hu fun j => by
    rw [hs]; exact additional_mono v w σ j
  simp only [hs] at hh
  exact hh

def mean (k d n : ℕ) (h : ε ∈ Probability)
    (G : Matching n k → Mask n d → ℝ) :=
  (Selection.Dist.uniform (Matching n k)).E (fun σ => (eraseMask h n d).E (G σ))

def bySize (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :=
  mean k d n h (nullity v w) / n / d

def marginal (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :=
  mean k d n h (leverage v w) / n / d

def bitError (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :=
  mean k d n h (freeCount v w) / n / d / 2

theorem by_size (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :
    bySize v w h n = entropyBits v w (fun _ => bec h) n := by
  simp only [bySize,mean,← mean_nullity,Selection.Dist.div,entropyBits,prior]
  unfold memory
  ring

theorem bayes (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) : bitError v w h n = ε*marginal v w h n/2 := by
  simp only [bitError,marginal,mean,expected_free,Selection.Dist.left]
  ring


theorem envelope (v : Fin k → Fin d) (w : Fin k → Fin m)
    (ha : a ∈ Probability) (hb : b ∈ Probability) (hu : a ≤ b) (n : ℕ) :
    (b-a)*marginal v w ha n ≤ bySize v w hb n - bySize v w ha n ∧
    bySize v w hb n - bySize v w ha n ≤ (b-a)*marginal v w hb n := by
  let p := Selection.Dist.uniform (Matching n k)
  have hl := p.mono (fun σ => (mask_secant v w σ ha hb hu).1)
  have hr := p.mono (fun σ => (mask_secant v w σ ha hb hu).2)
  rw [Selection.Dist.sub,Selection.Dist.left] at hl hr
  simp only [bySize,marginal,mean,← sub_div,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hl (by positivity)) (by positivity),
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hr (by positivity)) (by positivity)⟩

theorem marginal_nonneg (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) : 0 ≤ marginal v w h n := by
  have he {I : Type} [Fintype I] (p : Selection.Dist I) {g : I → ℝ} (hg : ∀ i, 0 ≤ g i) :
      0 ≤ p.E g := (p.const 0).symm.trans_le (p.mono hg)
  refine div_nonneg (div_nonneg (he _ fun σ => he _ fun s => ?_) (by positivity)) (by positivity)
  unfold leverage additional
  exact sum_nonneg fun _ _ => by split <;> norm_num

end
end OnePool.Erasure

module
public import Incidence.PairCounts

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


variable [DecidableEq Y]

def intensity (tag : Fin k → Y) (v : Fin k → Fin d) (p : Ports w) : ℝ :=
  (targets tag v p.val.1 p.val.2).card / (mass tag p.val.1 p.val.2 : ℝ)
def intensitySum (tag : Fin k → Y) (v : Fin k → Fin d) (w : Fin k → Fin m) :=
  ∑ p : Ports w, intensity tag v p

def leftRate (k n j : ℕ) := ((n-j*k:ℕ) : ℝ) / (n:ℝ)^2
def rightRate (n j : ℕ) := (n:ℝ) / ((n-j-1:ℕ) : ℝ)^2

variable (tag v) {A : Finset (Occ n w)}
theorem intensity_nn (p : Ports w) : 0 ≤ intensity tag v p := by unfold intensity; positivity
theorem intensitySum_nn (w : Fin k → Fin m) : 0 ≤ intensitySum tag v w :=
  sum_nonneg fun p _ => intensity_nn _ _ p

theorem weighted (p : Occ n w) (hp : p.1 ∈ unused A) :
    let i := p.2.val.1
    let l := p.2.val.2
    let c : ℝ := (targets tag v i l).card
    let r : ℝ := (candidates tag (unused A) i l).card
    weight tag v A * ((n - A.card*k : ℕ):ℝ) * c ≤ r * weight tag v (insert p A) ∧
    r * weight tag v (insert p A) ≤ weight tag v A * n * c := by
  intro i l c r
  let I := candidates tag (unused A) i l
  have he : r * weight tag v (insert p A) =
      (wireLaw n tag).E (fun e => if A ⊆ events v w e then
        ((coincident e v (unused A) i l).card : ℝ) else 0) := by
    refine Eq.trans ?_ (hit_all tag v A I Prod.fst Prod.snd)
    rw [sum_congr rfl (fun z hz => hit_constant v hp hz),sum_const,nsmul_eq_mul]
  rw [he,weight,← Selection.Dist.right,← Selection.Dist.right,← Selection.Dist.right,
    ← Selection.Dist.right]
  constructor <;> apply Selection.Dist.mono <;> intro e
  · split_ifs
    · simp only [one_mul,c];exact_mod_cast lower_coincidence e i l v A
    · simp
  split_ifs
  · simp only [one_mul,c];exact_mod_cast upper_coincidence e i l v (unused A)
  · simp

theorem fresh_increment (p : Occ n w) (hp : p.1 ∈ unused A) (hn : A.card+1 < n) :
    leftRate k n A.card * weight tag v A * intensity tag v p.2 ≤ weight tag v (insert p A) ∧
    weight tag v (insert p A) ≤ rightRate n A.card * weight tag v A * intensity tag v p.2 := by
  obtain ⟨hl,hu⟩ := weighted tag v p hp
  have hb := sample_bounds tag (unused A) p.2.val.1 p.2.val.2
  have hL : ((n-A.card-1:ℕ):ℝ)^2 * mass tag p.2.val.1 p.2.val.2 ≤
      ((candidates tag (unused A) p.2.val.1 p.2.val.2).card:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.sub_le_sub_right (unused_size A) 1) 2)).trans hb.1
  have hU : ((candidates tag (unused A) p.2.val.1 p.2.val.2).card:ℝ) ≤
      (n:ℝ)^2 * mass tag p.2.val.1 p.2.val.2 := by exact_mod_cast hb.2
  have h1 := hl.trans (mul_le_mul_of_nonneg_right hU (weight_nn _ _ _))
  have h2 := (mul_le_mul_of_nonneg_right hL (weight_nn _ _ _)).trans hu
  have hm : 0 < (mass tag p.2.val.1 p.2.val.2 : ℝ) := by exact_mod_cast mass_pos _ _ _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < ((n-A.card-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-A.card-1 by omega)
  unfold leftRate rightRate intensity
  constructor <;> field_simp <;> linarith only [h1,h2]
end Codes.Simple.ParallelPairs

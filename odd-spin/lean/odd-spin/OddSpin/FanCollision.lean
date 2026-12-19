module
public import OddSpin.FanJoin

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Conditional resampling in a finite fan
Each occupied child receives a fresh uniform label. A repeat can only
change the answer by the mass of pairs of paths making that choice. -/

variable {N n : ℕ} [NeZero N] {u m : ℝ} {ms : List ℝ} {T : Shape} {S A B : Team}

def childLaw (N : ℕ) [NeZero N] : Law (Fin N) where
  n := N
  positive := NeZero.pos N
  w := fun _ => 1/N
  pos := fun _ => div_pos one_pos (Nat.cast_pos.mpr (NeZero.pos N))
  total := by simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  val := id

lemma hit_prob (i : Fin N) : (childLaw N).avg (fun j => yes (j=i)) = 1/N := by
  unfold Law.avg
  rw [Finset.sum_eq_single (show Fin (childLaw N).n from i)]
  · change 1/(N:ℝ) * yes (i=i) = _
    simp
  · intro j _ hj
    change 1/(N:ℝ) * yes (j=i) = _
    rw [no_of hj,mul_zero]
  · intro hn; exact False.elim (hn (Finset.mem_univ _))

lemma collision (B : Team) (v : Assignment N (m::ms)) :
    (childLaw N).avg (fun j => ∑ i ∈ B, yes (j=firstDigit (v i))) = B.card/(N:ℝ) := by
  have he (f : Fin N → ℕ → ℝ) :
      (childLaw N).avg (fun j => ∑ i ∈ B, f j i) =
      ∑ i ∈ B, (childLaw N).avg fun j => f j i := by
    unfold Law.avg; simp only [Finset.mul_sum]; exact Finset.sum_comm
  rw [he]
  simp [hit_prob,div_eq_mul_inv]

lemma yes_nn' (p : Prop) : 0 ≤ yes p := by by_cases h : p <;> simp [h]

omit [NeZero N] in
lemma failure (v : Assignment N (m::ms)) (j : Fin N) (w : Assignment N ms)
    (hm : Ladder u (m::ms)) (ht : Valid n T)
    (ha : A ∈ parts T m S) (hd : Disjoint A B)
    (har : ∀ i ∈ A, ∀ k ∈ B, T i k < m) :
    yes (¬Matches u T (A∪B) (graft A v j w)) ≤
      yes (¬Matches u T B v) + (∑ i ∈ B, yes (j=firstDigit (v i))) + yes (¬Matches m T A w) := by
  have hx := yes_nn' (¬Matches u T B v)
  have hy := yes_nn' (¬Matches m T A w)
  have hz : 0 ≤ ∑ i ∈ B, yes (j=firstDigit (v i)) := Finset.sum_nonneg fun _ _ => yes_nn' _
  have h₁ := (le_abs_self _).trans (yes_bd (¬Matches u T (A∪B) (graft A v j w)))
  by_cases hv : Matches u T B v
  · by_cases hw : Matches m T A w
    · by_cases hc : ∀ i ∈ B, j ≠ firstDigit (v i)
      · rw [no_of (not_not.mpr (graft_matches hm ht ha hd har hv hw hc))]
        exact add_nonneg (add_nonneg hx hz) hy
      push Not at hc
      obtain ⟨i,hi,he⟩ := hc
      have hh := Finset.single_le_sum (f:=fun i => yes (j=firstDigit (v i)))
        (fun _ _ => yes_nn' _) hi
      rw [yes_of he] at hh
      linarith
    rw [yes_of hw]; linarith
  rw [yes_of hv]; linarith

def assemble (A : Team) (P : Law (Assignment N (m::ms))) (Q : Law (Assignment N ms)) :
    Law (Assignment N (m::ms)) :=
  P.raw ((childLaw N).raw Q Prod.mk) fun v a => graft A v a.1 a.2

lemma assemble_le (P : Law (Assignment N (m::ms))) (Q : Law (Assignment N ms))
    (hm : Ladder u (m::ms)) (ht : Valid n T)
    (ha : A ∈ parts T m S) (hd : Disjoint A B)
    (har : ∀ i ∈ A, ∀ k ∈ B, T i k < m) :
    (assemble A P Q).avg (fun v => yes (¬Matches u T (A∪B) v)) ≤
      P.avg (fun v => yes (¬Matches u T B v)) + B.card/(N:ℝ) +
      Q.avg (fun w => yes (¬Matches m T A w)) := by
  simp only [assemble,Law.raw_avg]
  refine le_trans (b:=P.avg (fun v => (childLaw N).avg (fun j => Q.avg fun w =>
    yes (¬Matches u T B v) + (∑ i ∈ B, yes (j=firstDigit (v i))) + yes (¬Matches m T A w)))) ?_ ?_
  · exact P.mono fun _ => (childLaw N).mono fun _ => Q.mono fun _ =>
      failure _ _ _ hm ht ha hd har
  simp only [Law.add,Law.const,collision,le_refl]


end
end OddSpin.Layer

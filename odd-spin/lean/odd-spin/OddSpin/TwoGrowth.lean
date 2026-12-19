module
public import OddSpin.BranchMass

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Two extensions without a condition on their mutual height

The mixed term is just a single extension satisfying both lists of
lower bounds. It does not depend on the order of the two lists. -/

abbrev Levels := ℕ → ℝ

variable {T U V : Shape} {i j l n : ℕ} {s t u : ℝ} {A B : Levels}

def hit (n : ℕ) (A : Levels) (U : Shape) (i : ℕ) := ∀ j < n, A j ≤ U i j
def Top (n : ℕ) (A : Levels) (j : ℕ) := j < n ∧ ∀ i < n, A i ≤ A j
def Fits (n : ℕ) (T : Shape) (A : Levels) (j : ℕ) := ∀ i < n, A i ≤ T j i
def Agrees (n : ℕ) (T U : Shape) := ∀ i < n, ∀ j < n, T i j = U i j

lemma add_agrees (h : n ≤ l) : Agrees n T (add T l i u) :=
  fun _ hi _ hj => (add_old (hi.trans_le h).ne (hj.trans_le h).ne).symm
lemma Agrees.trans (h : Agrees n T U) (h' : Agrees n U V) : Agrees n T V :=
  fun _ hi _ hj => (h _ hi _ hj).trans (h' _ hi _ hj)
lemma Agrees.hit_eq (h : Agrees n T U) (hi : i < n) : hit n A T i ↔ hit n A U i := by
  unfold hit
  exact forall_congr' fun j => forall_congr' fun hj => by rw [h i hi j hj]

lemma peak (hn : 0 < n) (A : Levels) : ∃ j, Top n A j := by
  obtain ⟨j,hj,hh⟩ := Finset.exists_max_image (Finset.range n) A
    ⟨0,Finset.mem_range.mpr hn⟩
  exact ⟨j,Finset.mem_range.mp hj,fun i h => hh i (Finset.mem_range.mpr h)⟩

lemma hit_peak (hv : Valid l U) (h : Agrees n T U)
    (hA : Top n A j) (i : ℕ) :
    hit n A U i ↔ Fits n T A j ∧ A j ≤ U i j := by
  constructor
  · intro hi
    refine ⟨fun k hk => ?_,hi _ hA.1⟩
    rw [h _ hA.1 _ hk]
    exact hv.lift ((hA.2 _ hk).trans ((hi _ hA.1).trans_eq (hv.comm _ _))) (hi k hk)
  · rintro ⟨he,hi⟩ k hk
    exact hv.lift ((hA.2 k hk).trans hi) ((he k hk).trans_eq (h _ hA.1 _ hk))

def weight (n : ℕ) (T : Shape) (A : Levels) (j : ℕ) :=
  yes (Fits n T A j) * ball n T j (A j)

lemma fresh_rule (hU : Valid l U) (h : Agrees n T U) (hn : n ≤ l)
    (hA : Top n A j) (hj : A j ∈ Icc (0:ℝ) 1) :
    fresh l U (fun V => yes (hit n A V l)) =
      yes (Fits n T A j) * ball l U j (A j) := by
  rw [← fresh_ball hU (hA.1.trans_le hn) hj,← fresh_scale]
  refine fresh_congr fun i _ u hu => ?_
  rw [hit_peak (hU.add_valid i hu) (h.trans (add_agrees hn)) hA,yes_and]

lemma fresh_single (hT : Valid n T) (hA : Top n A j) (hj : A j ∈ Icc (0:ℝ) 1) :
    fresh n T (fun V => yes (hit n A V n)) = weight n T A j :=
  fresh_rule hT (fun _ _ _ _ => rfl) le_rfl hA hj

lemma fresh_next (hT : Valid n T) (hA : Top n A j) (hj : A j ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) :
    fresh (n+1) (add T n i u) (fun V => yes (hit n A V (n+1))) =
      weight n T A j + yes (hit n A (add T n i u) n) := by
  rw [fresh_rule (hT.add_valid i hu) (add_agrees le_rfl) (Nat.le_succ _) hA hj,
      ball_step hA.1,hit_peak (hT.add_valid i hu) (add_agrees le_rfl) hA,yes_and,mul_add]
  rfl

lemma hit_meas (n : ℕ) (A : Levels) (i : ℕ) :
    Measurable (fun T => yes (hit n A T i)) := by
  apply yes_meas
  simp only [hit,ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (by fun_prop)

def twice (n : ℕ) (T : Shape) (g : Shape → ℝ) :=
  fresh n T (fun U => fresh (n+1) U g)

def both (n : ℕ) (A B : Levels) (U : Shape) :=
  yes (hit n A U n) * yes (hit n B U (n+1))

lemma first_hit (j : ℕ) : hit n A (add U (n+1) j u) n ↔ hit n A U n := by
  exact ((add_agrees (n:=n+1) (T:=U) (i:=j) (u:=u) le_rfl : Agrees (n+1) U _)
    |> fun h => (show hit n A U n ↔ hit n A (add U (n+1) j u) n by
      unfold hit
      exact forall_congr' fun _ => forall_congr' fun hi => by
        rw [h n (Nat.lt_succ_self _) _ (Nat.lt_succ_of_lt hi)])).symm

lemma two_value (hT : Valid n T)
    (hA : Top n A i) (hi : A i ∈ Icc (0:ℝ) 1)
    (hB : Top n B j) (hj : B j ∈ Icc (0:ℝ) 1) :
    twice n T (both n A B) = weight n T B j * weight n T A i +
      fresh n T (fun U => yes (hit n A U n)*yes (hit n B U n)) := by
  have h (U : Shape) : |weight n T B j * yes (hit n A U n)| ≤ |weight n T B j| *1 :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (yes_bd _) (abs_nonneg _))
  have h' (U : Shape) : |yes (hit n A U n)*yes (hit n B U n)| ≤ 1*1 :=
    (abs_mul _ _).trans_le (mul_le_mul (yes_bd _) (yes_bd _) (abs_nonneg _) zero_le_one)
  rw [twice,← fresh_single hT hA hi,← fresh_scale,← fresh_add n T
    (f:=fun U => weight n T B j * yes (hit n A U n))
    (g:=fun U => yes (hit n A U n)*yes (hit n B U n))
    (measurable_const.mul (hit_meas n A n)) ((hit_meas n A n).mul (hit_meas n B n)) h h']
  refine fresh_congr fun l _ u hu => ?_
  have he : fresh (n+1) (add T n l u) (both n A B) = fresh (n+1) (add T n l u)
      (fun V => yes (hit n A (add T n l u) n)*yes (hit n B V (n+1))) :=
    fresh_congr fun v _ t _ => by rw [both,first_hit]
  rw [he,fresh_scale,fresh_next hT hB hj hu]
  ring

theorem commute (hn : 0 < n) (hT : Valid n T)
    (hA : ∀ i < n, A i ∈ Icc (0:ℝ) 1) (hB : ∀ i < n, B i ∈ Icc (0:ℝ) 1) :
    twice n T (both n A B) = twice n T (both n B A) := by
  obtain ⟨i,hi⟩ := peak hn A
  obtain ⟨j,hj⟩ := peak hn B
  rw [two_value hT hi (hA _ hi.1) hj (hB _ hj.1),two_value hT hj (hB _ hj.1) hi (hA _ hi.1),
    mul_comm (weight n T B j)]
  exact congrArg (_+·) (fresh_congr fun _ _ _ _ => mul_comm _ _)

end
end OddSpin.Tree

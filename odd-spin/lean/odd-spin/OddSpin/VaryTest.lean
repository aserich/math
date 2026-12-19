module
public import OddSpin.Reweight

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Varying a leaf test in one old branch -/

variable {X : Type} {ms : List ℝ} {m : ℝ} {n i : ℕ} {S A : Team} {T U : Shape}

def branch (x : Tower X (m::ms)) (T : Shape) (f : ℕ → X → ℝ) (A : Team) : ℝ :=
  (kids x).avg fun y => test y T A f

def rest (x : Tower X (m::ms)) (T : Shape) (S : Team) (f : ℕ → X → ℝ) (A : Team) : ℝ :=
  ∏ B ∈ (parts T m S).erase A, branch x T f B

lemma test_split (x : Tower X (m::ms)) (f : ℕ → X → ℝ) (ha : A ∈ parts T m S) :
    test x T S f = rest x T S f A * branch x T f A :=
  (Finset.prod_erase_mul _ _ ha).symm

lemma test_apply (x : Tower X (m::ms)) (f : ℕ → X → ℝ)
    (h : Valid n T) (hm : m ≤ 1) (hs : smallSet n S) (ha : A ∈ parts T m S)
    (hi : i ∈ A) (g : X → ℝ) :
    test x T S (Function.update f i g) =
      rest x T S f A * branch x T (Function.update f i g) A := by
  rw [test_split x _ ha]
  congr 1
  apply Finset.prod_congr rfl
  intro B hB
  obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hB
  apply Law.congr
  intro k
  apply agree_test
  intro j hj z
  by_cases he : j = i
  · exact False.elim (hne ((covers h hm hs).eq _ hb _ ha j hj (he.symm ▸ hi)))
  rw [Function.update_of_ne he]

lemma test_linear (x : Tower X ms) (f : ℕ → X → ℝ)
    (h : Valid n T) (hm : Allowed ms) (hs : smallSet n S) (hi : i ∈ S)
    (a b : ℝ) (u v : X → ℝ) :
    test x T S (Function.update f i (fun z => a*u z+b*v z)) =
      a*test x T S (Function.update f i u) + b*test x T S (Function.update f i v) := by
  induction ms generalizing S with
  | nil =>
    have he (g : X → ℝ) :
        test x T S (Function.update f i g) = g (atom x) * ∏ j ∈ S.erase i, f j (atom x) := by
      rw [test,← Finset.mul_prod_erase _ _ hi,Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [he,he,he]; ring
  | cons m ms ih =>
    obtain ⟨A,ha,hA⟩ := (covers h hm.head hs).all i hi
    simp only [test_apply x f h hm.head hs ha hA,branch,
      ih _ hm.tail (hs.sub (part_sub ha)) hA,Law.add,Law.scale]
    ring

lemma test_zero (x : Tower X ms) (f : ℕ → X → ℝ)
    (h : Valid n T) (hm : Allowed ms) (hs : smallSet n S) (hi : i ∈ S) :
    test x T S (Function.update f i (fun _ => 0)) = 0 := by
  simpa using test_linear x f h hm hs hi 0 0 (fun _ => 0) (fun _ => 0)

lemma test_agree_out (x : Tower X ms) (he : Agrees n T U)
    (hs : smallSet n S) (f : ℕ → X → ℝ) (g : X → ℝ) :
    test x U S (Function.update f n g) = test x T S f :=
  test_congr x (fun _ _ i hi j hj => by rw [he i (hs i hi) j (hs j hj)])
    fun i hi a => by rw [Function.update_of_ne (hs i hi).ne]

lemma insert_small (hs : smallSet n S) : smallSet (n+1) (insert n S) := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hh
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hs i hh)


end
end OddSpin.Layer

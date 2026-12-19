module
public import OddSpin.RefCheck

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Joint spins on a prescribed finite family of paths

By multilinearity, the path tests with spin indicators give a
probability distribution. This does not assume any infinite extension
of a prescribed-tree law.
-/

open Set
variable {T : Shape} {ms : List ℝ} {n j : ℕ} {S : Team}

lemma test_nn (x : Spin ms) (T : Shape) (S : Team)
    (f : ℕ → Bool → ℝ) (hf : ∀ i b, 0 ≤ f i b) : 0 ≤ test x T S f := by
  induction ms generalizing S with
  | nil => rw [test]; exact Finset.prod_nonneg (fun _ _ => hf _ _)
  | cons m ms ih =>
    rw [test]
    exact Finset.prod_nonneg fun A _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg ((kids x).pos i).le (ih _ _)

lemma test_scale (x : Spin ms) (hm : Allowed ms) (hT : Valid n T) (hs : smallSet n S)
    (c : ℕ → ℝ) (f : ℕ → Bool → ℝ) :
    test x T S (fun i b => c i * f i b) = (∏ i ∈ S, c i) * test x T S f := by
  induction ms generalizing S with
  | nil => simp only [test,Finset.prod_mul_distrib]
  | cons m ms ih =>
    have hp := covers hT hm.head hs
    rw [test,test,←hp.prod c,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro A hA
    rw [←Law.scale]
    exact Law.congr _ (fun _ => ih _ hm.tail (hs.sub (hp.sub A hA)))

abbrev Sample (n : ℕ) := Fin n → Bool
def screen (f : ℕ → Bool → ℝ) (s : Sample j) (i : ℕ) (b : Bool) :=
  if hi : i<j then if s ⟨i,hi⟩ = b then f i b else 0 else f i b

lemma screen_next (f : ℕ → Bool → ℝ) (s : Sample j) (a : Bool) :
    screen f (Fin.snoc (α:=fun _ => Bool) s a) =
      Function.update (screen f s) j (fun b => if a=b then f j b else 0) := by
  ext i b
  rcases lt_trichotomy i j with hi|rfl|hi
  · rw [Function.update_of_ne hi.ne,screen,screen,dite_eq_left (Nat.lt_succ_of_lt hi),
      dite_eq_left hi,show (⟨i,Nat.lt_succ_of_lt hi⟩:Fin (j+1)) = Fin.castSucc ⟨i,hi⟩ from rfl,
      Fin.snoc_castSucc]
  · rw [Function.update_self,screen,dite_eq_left (Nat.lt_succ_self _),
      show (⟨i,Nat.lt_succ_self _⟩:Fin (i+1)) = Fin.last i from rfl,Fin.snoc_last]
  rw [Function.update_of_ne hi.ne',screen,screen,dite_eq_right (by omega),dite_eq_right hi.not_gt]

lemma expand_test (x : Spin ms) (hm : Allowed ms) (hT : Valid n T)
    (f : ℕ → Bool → ℝ) (hj : j ≤ n) :
    ∑ s : Sample j, test x T (Finset.range n) (screen f s) =
    test x T (Finset.range n) f := by
  induction j with
  | zero =>
    rw [Fintype.sum_unique]
    apply agree_test
    intro i _ b; simp [screen]
  | succ j ih =>
    rw [←ih (by omega),← Equiv.sum_comp (Fin.snocEquiv (n:=j) fun _ => Bool),
      Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.sum_bool]
    change test x T _ (screen f (Fin.snoc (α:=fun _ => Bool) s true)) +
      test x T _ (screen f (Fin.snoc (α:=fun _ => Bool) s false)) = _
    rw [screen_next,screen_next]
    have he := test_linear x (screen f s) hT hm (range_small n)
      (Finset.mem_range.mpr (show j<n by omega)) 1 1
      (fun b => if true=b then f j b else 0) (fun b => if false=b then f j b else 0)
    simp only [one_mul] at he
    rw [← he]
    congr 1
    funext i b
    by_cases hi : i=j
    · subst i; rw [Function.update_self,screen,dite_eq_right (lt_irrefl j)]
      cases b <;> simp
    rw [Function.update_of_ne hi]



def spinMass (x : Spin ms) (m : ℝ) (b : Names) (s : Sample n) :=
  given n m b (fun T => test x T (Finset.range n) (screen (fun _ _ => 1) s))

def evalWord (f : ℕ → Bool → ℝ) (s : Sample n) :=
  ∏ i : Fin n, f i (s i)

lemma screen_factor (x : Spin ms) (hm : Allowed ms) (ht : Valid n T)
    (f : ℕ → Bool → ℝ) (s : Sample n) :
    test x T (Finset.range n) (screen f s) =
    test x T (Finset.range n) (screen (fun _ _ => 1) s) * evalWord f s := by
  let c (i : ℕ) := if hi : i<n then f i (s ⟨i,hi⟩) else 1
  have hc : evalWord f s = ∏ i ∈ Finset.range n, c i := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp [evalWord,c]
  rw [hc,mul_comm,← test_scale x hm ht (range_small n)]
  apply agree_test
  intro i hi b
  simp only [screen,c,dite_eq_left (Finset.mem_range.mp hi)]
  split <;> simp_all only [mul_one,mul_zero]

lemma given_test (x : Spin ms) (ha : Allowed ms) (m : ℝ) (b : Names)
    (f : ℕ → Bool → ℝ) (n : ℕ) :
    ∑ s : Sample n, spinMass x m b s * evalWord f s =
      given n m b (fun T => test x T (Finset.range n) f) := by
  unfold spinMass given
  simp only [div_mul_eq_mul_div,← Finset.sum_div,← integral_mul_const]
  rw [← integral_finsetSum _ fun s _ =>
    ((test_reads x (screen (fun _ _ => 1) s) (range_small n)).int _).mul_const (evalWord f s)]
  congr 1
  apply integral_congr_ae
  filter_upwards [slice_ae n m b] with T ht
  simp only [← screen_factor x ha ht.1]
  exact expand_test x ha ht.1 f le_rfl

lemma spinMass_total (x : Spin ms) (ha : Allowed ms) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1)
    (hn : 0<n) (b : Names) : ∑ s : Sample n, spinMass x m b s = 1 := by
  have hh := given_test x ha m b (fun _ _ => 1) n
  simp only [evalWord,Finset.prod_const_one,mul_one,test_one,given] at hh
  rw [hh]
  exact div_self (mass_pos hn hm b).ne'

lemma spinMass_nn (x : Spin ms) (m : ℝ) (b : Names) (s : Sample n) :
    0 ≤ spinMass x m b s := by
  unfold spinMass given
  apply div_nonneg _ ((mass_eq _ _ _).symm ▸ measureReal_nonneg)
  exact integral_nonneg fun T => test_nn x T _ _ fun _ _ => by
    unfold screen; split_ifs <;> norm_num

end
end OddSpin.Layer

module
public import Selection.TupleSplit

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q S : Type} {k n : ℕ} {a b t s T C D M h ε δ : ℝ} {W : (Fin k → Q) → ℝ}

def singleMark (W : (Fin k → Q) → ℝ) (j : Fin k) (w : Links n k) :=
  tupleTest W (star j w)

theorem skip_test (W : (Fin k → Q) → ℝ) (w : Links n k) :
    tupleTest W (skip w) = tupleTest W w ∘ old := rfl

theorem single_apply (W : (Fin k → Q) → ℝ) (j : Fin k) (w : Links n k)
    (z : Config Q (n+1)) :
    singleMark W j w z = W (Function.update (old z ∘ w) j (fresh z)) := by
  apply congrArg W
  ext i
  by_cases hi : i = j
  · simp [star,hi,fresh]
  simp [star,hi,skip,old,Fin.tail]

variable [NeZero n]

def slotRate (t : ℝ) (A : Fin k → Links n k → S → ℝ) :=
  t • (∑ j, draw (tuples n k) (A j) : Rate S)

theorem slot_apply (t : ℝ) (A : Fin k → Links n k → S → ℝ) (f : (S → ℝ) → ℝ) :
    slotRate t A f = t * ∑ j, (tuples n k).E (fun w => f (A j w)) := by
  simp only [slotRate,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,draw]

theorem slot_mass (t : ℝ) (A : Fin k → Links n k → S → ℝ) :
    mass (slotRate t A) = t * k := by
  simp [mass,slot_apply]

theorem slotRate_valid (ht : 0 ≤ t) (hb : 1 ≤ b) {A : Fin k → Links n k → S → ℝ}
    (h : ∀ j w, A j w ∈ box S 0 b) : Valid (slotRate t A) b :=
  (valid_sum _ hb fun j _ => draw_valid _ hb (h j)).scale ht

def singles (n : ℕ) [NeZero n] (W : (Fin k → Q) → ℝ) (t : ℝ) :
    Rate (Config Q (n+1)) := slotRate t (singleMark W)

theorem Window.singles_valid (H : Window W a b) (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    Valid (singles n W t) b := slotRate_valid ht H.one fun _ _ _ => H.bound _

theorem singles_apply (W : (Fin k → Q) → ℝ) (t : ℝ) (f : (Config Q (n+1) → ℝ) → ℝ) :
    singles n W t f = t / (n:ℝ)^k * singleSum (f ∘ tupleTest W) := by
  simp only [singles,slot_apply,tuples,Dist.uniform_E,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,← Finset.sum_div,singleSum,singleMark,Function.comp_apply]
  rw [← mul_div_assoc,div_mul_eq_mul_div]

def restRate (n : ℕ) [NeZero n] (W : (Fin k → Q) → ℝ) (T : ℝ) :
    Rate (Config Q (n+1)) :=
  graphRate W T - (pull (graphRate W (earlier k T n)) old + singles n W (earlier k T n))

theorem split_graph (n : ℕ) [NeZero n] (W : (Fin k → Q) → ℝ) (T : ℝ) :
    graphRate W T = pull (graphRate W (earlier k T n)) old +
      singles n W (earlier k T n) + restRate n W T := (add_sub_cancel _ _).symm

theorem rest_mass (n : ℕ) [NeZero n] (W : (Fin k → Q) → ℝ) (T : ℝ) :
    mass (restRate n W T) = repeats k T n := by
  have he := congrArg mass (split_graph n W T)
  rw [mass_add,mass_add,pull_mass,graph_mass,graph_mass,Fintype.card_fin,Fintype.card_fin,
    singles,slot_mass,Nat.cast_succ] at he
  unfold repeats correction
  linarith

theorem Regular.minus {L K : Rate S} (l : Regular L) (r : Regular K) :
    Regular (L - K) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ K]
  exact l.add_reg (r.scale _)

theorem Window.rest_valid (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (n : ℕ) [NeZero n] : Valid (restRate n W T) b := by
  have ho := graph_valid (V := Fin n) H.one H.bound (earlier_mem k n ht).1
  refine ⟨(graph_valid H.one H.bound ht).minus
    ((ho.pull old).plus (H.singles_valid (earlier_mem k n ht).1 n)).toRegular,H.one,?_⟩
  intro f _ hf
  let F : Links (n+1) k → ℝ := f ∘ tupleTest W
  have hn := cast_pos n
  let scale₀ := ((n:ℝ)+1)*T / ((n:ℝ)+1)^k / n
  have he : earlier k T n / (n:ℝ)^k = scale₀ := earlier_scale hk n T
  have he' : (n:ℝ) * earlier k T n / (n:ℝ)^k = n * scale₀ := by
    rw [mul_div_assoc,he]
  have hl : ((n:ℝ)+1)*T / ((n:ℝ)+1)^k = n * scale₀ := (mul_div_cancel₀ _ hn.ne').symm
  have hx := mul_le_mul_of_nonneg_left (split_le (F := F)
    (fun _ => hf _ (fun _ => H.bound _))) (show 0 ≤ scale₀ by unfold scale₀; positivity)
  rw [restRate,Pi.sub_apply,Pi.add_apply,sub_nonneg,pull_apply,singles_apply,graphRate,graphRate,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_succ,he',he,hl]
  change n * scale₀ * baseline F + scale₀ * singleSum F ≤ n * scale₀ * ∑ i, F i
  linarith

end
end Selection


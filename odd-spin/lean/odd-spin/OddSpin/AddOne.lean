module
public import OddSpin.Packet

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
namespace OddSpin.Join
noncomputable section
variable {F G : Counts → ℝ} {B : ℝ} {r s : Rates} {d e : ℝ≥0} {p : Counts}


/-! # The Poisson add-one rule with linear-growth test functions -/

def Lips (B : ℝ) (F : Counts → ℝ) := ∀ n m, |F (n+m)-F n| ≤ B*size m

lemma lips (hL : ∀ n, |F (n+left)-F n| ≤ B) (hR : ∀ n, |F (n+right)-F n| ≤ B) :
    Lips B F := by
  intro n m
  have add (q u : Counts) (hs : size u = 1) (hu : ∀ n, |F (n+u)-F n| ≤ B)
      (h : |F (n+q)-F n| ≤ B*size q) : |F (n+(q+u))-F n| ≤ B * size (q+u) := by
    rw [←add_assoc,size_add,hs]
    linarith [abs_sub_le (F (n+q+u)) (F (n+q)) (F n),hu (n+q)]
  obtain ⟨i,j⟩ := m
  induction j with
  | succ j ih => exact add (i,j) right (by simp [size,right]) hR ih
  | zero =>
    induction i with
    | zero => simp [show ((0,0) : Counts) = 0 from rfl,size]
    | succ i ih => exact add (i,0) left (by simp [size,left]) hL ih

lemma bounded_lips (hf : ∀ n, |F n| ≤ B) : Lips (2*B) F := by
  exact lips (fun n => by linarith [abs_sub (F (n+left)) (F n),hf n,hf (n+left)])
    (fun n => by linarith [abs_sub (F (n+right)) (F n),hf n,hf (n+right)])

lemma Lips.pos (h : Lips B F) : 0 ≤ B := by
  simpa [size,left] using (abs_nonneg _).trans (h 0 left)

lemma Lips.int (h : Lips B F) (r : Rates) (n : Counts) :
    Integrable (fun m => F (n+m)) (law r) :=
  ((integrable_const |F n|).add ((size_integrable r).const_mul B)).mono' .of_discrete <|
    Eventually.of_forall fun m => by
      change ‖F (n+m)‖ ≤ |F n| + B*size m
      rw [Real.norm_eq_abs]
      linarith [h n m,abs_sub_abs_le_abs_sub (F (n+m)) (F n)]

lemma Lips.int₀ (h : Lips B F) (r : Rates) : Integrable F (law r) := by simpa using h.int r 0

def jump (p : Counts) (F : Counts → ℝ) (n : Counts) := F (n+p)-F n

lemma Lips.jump_bound (h : Lips B F) (hp : size p = 1) (n : Counts) : |jump p F n| ≤ B := by
  simpa [jump,hp] using h n p

lemma Lips.jump_int (h : Lips B F) (r : Rates) (p : Counts) : Integrable (jump p F) (law r) :=
  Integrable.of_bound .of_discrete _ (Eventually.of_forall fun n =>
    (Real.norm_eq_abs _).trans_le (h n p))

lemma csum (h : Lips B F) (r s : Rates) :
    pressure F (r+s) = pressure (shift s F) r := by
  have hi := h.int₀ (r+s)
  rw [law_add] at hi
  rw [pressure,law_add,integral_conv hi]
  rfl

lemma Lips.shifted (h : Lips B F) (s : Rates) : Lips B (shift s F) := by
  intro n p
  rw [shift,shift,←integral_sub (h.int s _) (h.int s _),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((h.int s (n+p)).sub (h.int s n)).norm
    (integrable_const (B*size p)) ?_).trans (by simp)
  intro i
  change ‖F (n+p+i) - F (n+i)‖ ≤ _
  rw [Real.norm_eq_abs,add_right_comm]
  exact h _ _

lemma Lips.close (h : Lips B F) (r s : Rates) :
    |pressure F (r+s)-pressure F r| ≤ B*((s.1:ℝ)+s.2) := by
  rw [add_comm,csum h]
  change |(∫ i, shift r F i ∂law s) - (∫ i, F i ∂law r)| ≤ _
  have hu : (∫ i, F i ∂law r) = ∫ _i, shift r F 0 ∂law s := by simp [shift]
  rw [hu,←integral_sub ((h.shifted r).int₀ s) (integrable_const _),←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (((h.shifted r).int₀ s).sub (integrable_const (shift r F 0))).norm
    ((size_integrable s).const_mul B) fun i => ?_).trans (by rw [integral_const_mul,size_mean])
  simpa [Real.norm_eq_abs] using h.shifted r 0 i


end
end OddSpin.Join

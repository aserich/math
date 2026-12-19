module
public import OddSpin.L1Box

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Compactness for continuous tree laws using countably many rounded arrays -/
open Set Moment

structure Record where
  ms : List ℝ
  grid : ordered ms
  mark : Mark ms

def Record.box (x : Record) := vec x.mark
def Record.site (x : Record) (c : ℝ) {a : ℝ} (ha : Tiny a) := value c ha x.mark
def Record.out (x : Record) (c : ℝ) {a : ℝ} (ha : Tiny a) := reply c ha x.mark
def Record.read (x : Record) (k : ℕ) := moment x.mark OneStep.sign k

lemma Record.cube (x : Record) : Cube x.box := vec_cube _
lemma Record.profile (x : Record) : Heat.CDF (pair x.box) := pair_cdf _ x.grid
lemma Record.test (x : Record) (k : ℕ) : Test (x.read k) :=
  (moment_reads x.mark OneStep.sign k).test
lemma Record.bd (x : Record) (k : ℕ) (T : Shape) : |x.read k T| ≤ 1 :=
  read_bd _ T (Finset.range k)

def stepDown (r : ℕ) (t : ℝ) := (⌊(r+1:ℝ)*t⌋:ℝ)/(r+1:ℝ)

lemma step_clock (r : ℕ) : Schedule (stepDown r) := by
  refine ⟨?_,by simp [stepDown],?_⟩
  · intro t v h
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr
      (Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity)))) (by positivity)
  have hh : (⌊(r+1:ℝ)⌋:ℝ) = r+1 := by
    rw [← Nat.cast_add_one,Int.floor_natCast,Int.cast_natCast]
  rw [stepDown,mul_one,hh,div_self (by positivity)]

lemma step_gap (r : ℕ) (t : ℝ) : |stepDown r t-t| ≤ 1/(r+1:ℝ) := by
  have hp : 0 < (r+1:ℝ) := by positivity
  have h := Int.floor_le ((r+1:ℝ)*t)
  have h' := Int.lt_floor_add_one ((r+1:ℝ)*t)
  rw [stepDown,abs_le]
  constructor <;> field_simp <;> linarith

abbrev Snapshot := ℕ × (Σ k : ℕ, Fin k → Fin k → ℤ)

def matrix (r k : ℕ) (z : Fin k → Fin k → ℤ) : Shape := fun i j =>
  if h : i<k ∧ j<k then z ⟨i,h.1⟩ ⟨j,h.2⟩ / (r+1:ℝ) else 0

lemma rounded {k : ℕ} {T : Shape} (h : Valid k T) (r : ℕ) :
    ∃ z, warp (stepDown r) T = matrix r k z := by
  refine ⟨fun i j => ⌊(r+1:ℝ)*T i j⌋,?_⟩
  funext i j
  rw [matrix]
  split
  · rfl
  next h' =>
    have ht : T i j = 0 := by
      by_cases hi : i < k
      · rw [h.comm]; exact h.upper (not_lt.mp (fun hj => h' ⟨hi,hj⟩)) _
      exact h.upper (not_lt.mp hi) _
    rw [warp,ht,(step_clock r).zero]

def digit (x : Record) (s : Snapshot) : Tree.Val :=
  ⟨x.read s.2.1 (matrix s.1 s.2.1 s.2.2),abs_le.mp (x.bd ..)⟩

lemma rounded_limit (u : ℕ → Record) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ∀ T, Valid k T → ∀ r,
      ∃ t, Tendsto (fun n => (u (φ n)).read k (warp (stepDown r) T)) atTop (𝓝 t) := by
  obtain ⟨z,φ,hφ,hz⟩ := CompactSpace.tendsto_subseq (fun n => digit (u n))
  refine ⟨φ,hφ,fun k T h r => ?_⟩
  obtain ⟨l,hl⟩ := rounded h r
  rw [hl]
  exact ⟨_,(continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp hz (r,⟨k,l⟩))⟩

def stageError (x y : Record) (k r : ℕ) :=
  ∫ T, |x.read k (warp (stepDown r) T) - y.read k (warp (stepDown r) T)| ∂law k

lemma coupled_limit (u : ℕ → Record) (k r : ℕ)
    (h : ∀ T, Valid k T → ∃ t, Tendsto (fun n => (u n).read k (warp (stepDown r) T))
      atTop (𝓝 t)) :
    Tendsto (fun i : ℕ × ℕ => stageError (u i.1) (u i.2) k r) atTop (𝓝 0) := by
  have hs : Tendsto (Prod.fst (α:=ℕ) (β:=ℕ)) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop_prod_self.mpr ⟨n,fun _ _ h _ => h⟩
  have ht : Tendsto (Prod.snd (α:=ℕ) (β:=ℕ)) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop_prod_self.mpr ⟨n,fun _ _ _ h => h⟩
  rw [show (0:ℝ) = ∫ _ : Shape, (0:ℝ) ∂law k by simp]
  unfold stageError
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1+1)
  · exact Eventually.of_forall fun i => (((u i.1).test k |>.sub' ((u i.2).test k)).abs.comp
      (step_clock r).meas).meas.aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun T => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add ((u i.1).bd ..) ((u i.2).bd ..))
  · exact integrable_const _
  filter_upwards [valid_ae k] with T hT
  obtain ⟨_,ha⟩ := h T hT
  simpa using ((ha.comp hs).sub (ha.comp ht)).abs


end
end OddSpin.Layer

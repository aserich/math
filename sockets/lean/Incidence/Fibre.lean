module
public import Incidence.Harmonic
public import Incidence.PriorEntropy

@[expose] public section
open Real Finset Filter Topology Selection
open scoped Classical
noncomputable section
namespace Codes.Parallel
variable {n : ℕ}


def diff (e : Shuffle n) (b a : Word n) : Word n :=
  fun i => (a (e i) ^^ a i) ^^ b i

def translate (x y : Word n) : Word n := fun i => x i ^^ y i

theorem twice (x y : Word n) : translate x (translate x y) = y := by
  ext i; simp [translate]

theorem same (e : Shuffle n) (b x y : Word n) :
    diff e b y = diff e b x ↔ steady e (translate x y) := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [diff,translate]
  cases x i <;> cases x (e i) <;> cases y i <;> cases y (e i) <;> cases b i <;> decide

def kernel (e : Shuffle n) (b x : Word n) :
    {y : Word n // diff e b y = diff e b x} ≃ Steady e where
  toFun y := ⟨_,(same e b x _).mp y.property⟩
  invFun z := ⟨translate x z.val, (same e b x _).mpr (by rw [twice]; exact z.property)⟩
  left_inv y := Subtype.ext (twice _ _)
  right_inv y := Subtype.ext (twice _ _)

def given (e : Shuffle n) (b : Word n) :=
  (Selection.Dist.uniform (Word n)).image (diff e b)

theorem mass (e : Shuffle n) (b x : Word n) :
    given e b (diff e b x) = (2:ℝ) ^ cycles e / 2 ^ n := by
  have hc := (Fintype.card_congr (kernel e b x)).trans (dimension e)
  rw [Fintype.card_subtype] at hc
  change (Selection.Dist.uniform (Word n)).E _ = _
  rw [Selection.Dist.uniform_E]
  rw [show (2:ℝ)^cycles e = ↑(univ.filter fun y => diff e b y = diff e b x).card by exact_mod_cast hc.symm]
  rw [← sum_boole]
  congr 1
  · apply sum_congr rfl
    intro i _
    split_ifs <;> rfl
  · simp [Word]

theorem difference_entropy (e : Shuffle n) (b : Word n) :
    entropy (given e b) = (n - cycles e : ℝ) * log 2 := by
  rw [entropy]
  unfold given
  rw [Selection.Dist.image_E]
  change -(Selection.Dist.uniform (Word n)).E (fun x => log (given e b (diff e b x))) = _
  simp only [mass,Selection.Dist.const]
  rw [log_div (by positivity) (by positivity),log_pow,log_pow]
  ring

def mixed (e : Shuffle n) (q : Selection.Dist (Word n)) :=
  (q.prod (Selection.Dist.uniform (Word n))).image fun x => diff e x.1 x.2

theorem mixed_mass (e : Shuffle n) (q : Selection.Dist (Word n)) (s : Word n) :
    mixed e q s ≤ (2:ℝ)^cycles e / 2^n := by
  have he : mixed e q s = q.E (fun b => given e b s) := by
    change (q.prod _).E _ = _
    rw [Selection.Dist.prod_E];rfl
  rw [he]
  refine le_trans (q.mono ?_) (q.const _).le
  intro b
  by_cases hx : ∃ x, diff e b x = s
  · obtain ⟨x,rfl⟩ := hx
    exact (mass e b x).le
  have hz : given e b s = 0 := by
    change (Selection.Dist.uniform (Word n)).E _ = _
    rw [Selection.Dist.uniform_E]
    push Not at hx
    simp [hx]
  rw [hz]; positivity


theorem syndrome_entropy (e : Shuffle n) (q : Selection.Dist (Word n)) :
    entropy (mixed e q) / log 2 ∈ Set.Icc (n - cycles e : ℝ) n := by
  let p := mixed e q
  have hh : 0 < log 2 := by positivity
  constructor
  · rw [le_div_iff₀ hh,entropy,le_neg]
    have he : -((n - cycles e : ℝ)*log 2) = log ((2:ℝ)^cycles e / 2^n) := by
      rw [log_div (by positivity) (by positivity),log_pow,log_pow]
      ring
    rw [he]
    refine le_trans ?_ (p.const _).le
    apply sum_le_sum
    intro i _
    obtain h|h := (p.nn i).eq_or_lt
    · change p i * _ ≤ _
      simp [h.symm]
    exact mul_le_mul_of_nonneg_left (log_le_log h (mixed_mass e q i)) h.le
  rw [div_le_iff₀ hh]
  simpa [Word,log_pow] using (Profiles.finite_entropy p).2
end Codes.Parallel

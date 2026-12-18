module
public import Bethe.ShiftedWitness
public import Bethe.Largest

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W}
variable {r i j k : ℕ} {u z : ℕ → ℕ → ℝ} {s t δ : ℝ}

/-- A message field on a *single* realization. No measurability or
equivariance assumption is made of competitors on this realization. -/
def Equation (a : Net c W) (r : ℕ) (t : ℝ) (u : ℕ → ℕ → ℝ) :=
  ∀ i, a.Reach r i → ∀ j ∈ a.near i,
    u i j = a.b i + t + ∑ k ∈ (a.near i).erase j, g c (a.w i k) (u k i)

def Positive (a : Net c W) (r : ℕ) (u : ℕ → ℕ → ℝ) :=
  ∀ i, a.Reach r i → ∀ j ∈ a.near i, 0 ≤ u i j

theorem solutionAt.fields (h : solutionAt t (a,r)) : a.Equation r t a.u ∧ a.Positive r a.u :=
  ⟨fun i hi j hj => ((h i hi).2 j hj).2,fun i hi j hj => ((h i hi).2 j hj).1⟩

theorem Equation.lower (h : a.Equation r t u) (hp : a.Positive r u) (hc : 0 < c)
    (hi : a.Reach r i) (hj : j ∈ a.near i) : t ≤ u i j := by
  rw [h i hi j hj]
  refine (le_add_of_nonneg_left (a.hb i).1).trans (le_add_of_nonneg_right
    (sum_nonneg fun k hk => g_nn hc (a.hw _ _).1 ?_))
  have he := mem_of_mem_erase hk
  exact hp _ (Relation.ReflTransGen.tail hi he) _ (a.sym i k he)

theorem Equation.spread_bound (h : a.Equation r s z) (hu : a.Equation r t u)
    (hp : a.Positive r u) (hc : 0 < c) (h₁ : c ≤ 1) (hs : s ≤ t)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ht : δ ≤ t) (n : ℕ) :
    ∀ i, a.Reach r i → ∀ j ∈ a.near i, z i j ≤ exp (spread c W δ n) * u i j := by
  have hW := (a.hb r).1.trans (a.hb r).2
  have he {L : ℝ} (hL : 0 ≤ L)
      (hg : ∀ i, a.Reach r i → ∀ k ∈ a.near i,
        g c (a.w i k) (z k i) ≤ exp L * g c (a.w i k) (u k i)) :
      ∀ i, a.Reach r i → ∀ j ∈ a.near i, z i j ≤ exp L * u i j := by
    intro i hi j hj
    rw [h i hi j hj,hu i hi j hj]
    refine (add_le_add (add_le_add le_rfl hs) le_rfl).trans ?_
    exact bunch _ (add_nonneg (a.hb i).1 (hd.le.trans ht)) hL
      (fun k hk => hg _ hi _ (mem_of_mem_erase hk))
  induction n with
  | zero =>
    rw [spread_zero]
    refine he (initial_pos hW hd).le fun i hi k hk => ?_
    exact g_first hc h₁ (a.hw _ _).1 (a.hw _ _).2 hd hd'
      (ht.trans (hu.lower hp hc (Relation.ReflTransGen.tail hi hk) (a.sym _ _ hk))) _
  | succ n ih =>
    refine he (spread_pos c hW hd _).le fun i hi k hk => ?_
    rw [spread_succ]
    have hn := Relation.ReflTransGen.tail hi hk
    exact g_contract hc h₁ (a.hw _ _).1 (a.hw _ _).2 hd hd'
      (ht.trans (hu.lower hp hc hn (a.sym _ _ hk))) (spread_pos c hW hd _).le
      (ih _ hn _ (a.sym _ _ hk))

theorem Equation.le (h : a.Equation r s z) (hu : a.Equation r t u)
    (hp : a.Positive r u) (hc : 0 < c) (h₁ : c ≤ 1) (hs : s ≤ t) (ht : 0 < t)
    (hi : a.Reach r i) (hj : j ∈ a.near i) : z i j ≤ u i j := by
  have hW := (a.hb r).1.trans (a.hb r).2
  have hd : 0 < min t 1 := lt_min ht one_pos
  have he := ge_of_tendsto (((continuous_exp.tendsto _).comp
    (spread_limit c hW hd)).mul_const (u i j))
    (Eventually.of_forall fun n => h.spread_bound hu hp hc h₁ hs hd (min_le_right _ _)
      (min_le_left _ _) n i hi j hj)
  simpa only [exp_zero,one_mul] using he

theorem pointwise_unique (hc : 0 < c) (h₁ : c ≤ 1) (ht : 0 < t)
    (hu : a.Equation r t u) (hz : a.Equation r t z)
    (hp : a.Positive r u) (hq : a.Positive r z) :
    ∀ i, a.Reach r i → ∀ j ∈ a.near i, u i j = z i j :=
  fun _ hi _ hj => (hu.le hz hq hc h₁ le_rfl ht hi hj).antisymm
    (hz.le hu hp hc h₁ le_rfl ht hi hj)

/-- Start each incoming factor at its limit for infinite input.
Iteration from this first finite level is decreasing. -/
def wired (a : Net c W) (t : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0,i,j => a.b i + t + ∑ k ∈ (a.near i).erase j, log (1+a.w i k)
  | n+1,i,j => a.b i + t + ∑ k ∈ (a.near i).erase j, g c (a.w i k) (wired a t n k i)

def highest (a : Net c W) (t : ℝ) (i j : ℕ) := ⨅ n, a.wired t n i j

theorem wired_nn (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (n i j : ℕ) : 0 ≤ a.wired t n i j := by
  induction n generalizing i j with
  | zero =>
    rw [wired]
    exact add_nonneg (add_nonneg (a.hb _).1 ht) (sum_nonneg fun k _ =>
      log_nonneg (le_add_of_nonneg_right (a.hw _ _).1))
  | succ n ih =>
    rw [wired]
    exact add_nonneg (add_nonneg (a.hb _).1 ht) (sum_nonneg fun k _ =>
      g_nn hc (a.hw _ _).1 (ih k i))

theorem wired_anti (hc : 0 < c) (a : Net c W) (t : ℝ) (i j : ℕ) :
    Antitone (fun n => a.wired t n i j) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing i j with
  | zero =>
    rw [wired,wired]
    exact add_le_add le_rfl (sum_le_sum fun k _ => g_le hc (a.hw _ _).1 _)
  | succ n ih =>
    rw [wired,wired]
    exact add_le_add le_rfl (sum_le_sum fun k _ => g_mono hc (a.hw _ _).1 (ih k i))

theorem wired_limit (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (i j : ℕ) :
    Tendsto (fun n => a.wired t n i j) atTop (𝓝 (a.highest t i j)) :=
  tendsto_atTop_ciInf (wired_anti hc a t i j)
    ⟨0,by rintro _ ⟨n,rfl⟩;exact wired_nn hc ht a n i j⟩

theorem highest_nn (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (i j : ℕ) :
    0 ≤ a.highest t i j := ge_of_tendsto (wired_limit hc ht a i j)
  (Eventually.of_forall fun n => wired_nn hc ht a n i j)

theorem highest_eq (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (i j : ℕ) :
    a.highest t i j = a.b i + t +
      ∑ k ∈ (a.near i).erase j, g c (a.w i k) (a.highest t k i) := by
  have hh := (wired_limit hc ht a i j).comp (tendsto_add_atTop_nat 1)
  have he := Tendsto.const_add (a.b i + t) (tendsto_finsetSum ((a.near i).erase j)
    fun k _ => g_tendsto hc (a.hw i k).1 (wired_limit hc ht a k i) tendsto_const_nhds)
  exact tendsto_nhds_unique hh (he.congr' (Eventually.of_forall fun n => by simp only [Function.comp_apply,wired]))

theorem highest_solves (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (r : ℕ) :
    a.Equation r t (a.highest t) ∧ a.Positive r (a.highest t) :=
  ⟨fun i _ j _ => highest_eq hc ht _ i j,fun i _ j _ => highest_nn hc ht _ i j⟩

theorem Equation.dominated (h : a.Equation r s u) (hc : 0 < c) (ht : 0 ≤ t) (hs : s ≤ t)
    (hi : a.Reach r i) (hj : j ∈ a.near i) : u i j ≤ a.highest t i j := by
  refine ge_of_tendsto (wired_limit hc ht a i j) (Eventually.of_forall ?_)
  intro n
  induction n generalizing i j with
  | zero =>
    rw [h _ hi _ hj,wired]
    exact add_le_add (add_le_add le_rfl hs) (sum_le_sum fun k _ => g_le hc (a.hw _ _).1 _)
  | succ n ih =>
    rw [h _ hi _ hj,wired]
    refine add_le_add (add_le_add le_rfl hs) (sum_le_sum fun k hk => g_mono hc (a.hw _ _).1 ?_)
    have he := mem_of_mem_erase hk
    exact ih (Relation.ReflTransGen.tail hi he) (a.sym i k he)

end
end Bethe.Net

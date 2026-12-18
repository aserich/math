module
public import Cycles.Density

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real Filter Topology
open scoped Classical

/-- A finite object with a distinguished random root. -/
structure RootSample (A : Type 1) where
  I : Type
  [fi : Fintype I]
  law : Dist I
  atRoot : I → A

attribute [instance] RootSample.fi

namespace RootSample
variable {A : Type 1}
def avg (G : RootSample A) (f : A → ℝ) := G.law.E (fun i => f (G.atRoot i))
end RootSample

/-- Ball types are rooted isomorphism classes. A local limit is specified by
its probabilities on the ball types at each radius. -/
structure Balls (A : Type 1) where
  iso : ℕ → Setoid A

namespace Balls
variable {A : Type 1} (B : Balls A)
abbrev Kind (r : ℕ) := Quotient (B.iso r)
def kind (r : ℕ) (a : A) : B.Kind r := Quotient.mk (B.iso r) a
abbrev Law := (r : ℕ) → B.Kind r → ℝ

def freq (G : RootSample A) (r : ℕ) (t : B.Kind r) :=
  G.avg (fun a => if B.kind r a = t then 1 else 0)

def Converges (G : ℕ → RootSample A) (μ : B.Law) : Prop :=
  ∀ r t, Tendsto (fun j => B.freq (G j) r t) atTop (𝓝 (μ r t))

def eval (μ : B.Law) (r : ℕ) (f : A → ℝ) := ∑' t : B.Kind r, μ r t * f t.out

def types (G : ℕ → RootSample A) (r : ℕ) : Set (B.Kind r) :=
  Set.range (fun x : Σ j, (G j).I => B.kind r ((G x.1).atRoot x.2))

def FiniteTypes (G : ℕ → RootSample A) := ∀ r, (B.types G r).Finite

def Invariant (r : ℕ) (f : A → ℝ) :=
  ∀ x y, (B.iso r).r x y → f x = f y

variable {B} {G : ℕ → RootSample A} {μ : B.Law} {r : ℕ}

theorem invariant_out {f : A → ℝ} (h : B.Invariant r f) (x : A) :
    f (B.kind r x).out = f x :=
  h _ _ (Quotient.exact (Quotient.out_eq _))

theorem freq_zero {t : B.Kind r} (h : t ∉ B.types G r) (j : ℕ) :
    B.freq (G j) r t = 0 := by
  have hn (i : (G j).I) : B.kind r ((G j).atRoot i) ≠ t :=
    fun e => h ⟨⟨j,i⟩,e⟩
  simp [freq,RootSample.avg,hn]

theorem outside (h : B.Converges G μ) {t : B.Kind r} (ht : t ∉ B.types G r) :
    μ r t = 0 := by
  have hh := h r t
  simp only [freq_zero ht] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

theorem finite_eval (h : B.Converges G μ) (hf : (B.types G r).Finite) (f : A → ℝ) :
    B.eval μ r f = ∑ t ∈ hf.toFinset, μ r t * f t.out := by
  apply tsum_eq_sum
  intro t ht
  rw [outside h (mt hf.mem_toFinset.mpr ht),zero_mul]

theorem finite_avg (hf : (B.types G r).Finite) {f : A → ℝ} (hi : B.Invariant r f) (j : ℕ) :
    (G j).avg f = ∑ t ∈ hf.toFinset, B.freq (G j) r t * f t.out := by
  simp only [freq,RootSample.avg,← Dist.right,← Dist.sum]
  apply Dist.eq
  intro i
  have ht : B.kind r ((G j).atRoot i) ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨⟨j,i⟩,rfl⟩
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,ite_eq_left ht,invariant_out hi]

theorem uniform_bound (h : B.Converges G μ) (hf : (B.types G r).Finite)
    (j : ℕ) {f : A → ℝ} (hi : B.Invariant r f) {C : ℝ}
    (hb : ∀ j i, |f ((G j).atRoot i)| ≤ C) :
    |(G j).avg f - B.eval μ r f| ≤
    ∑ t ∈ hf.toFinset, |B.freq (G j) r t - μ r t| * C := by
  rw [finite_eval h hf,finite_avg hf hi,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro t ht
  rw [← sub_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨⟨k,i⟩,rfl⟩ := hf.mem_toFinset.mp ht
  rw [invariant_out hi]
  exact hb k i

theorem uniform (h : B.Converges G μ) (hf : B.FiniteTypes G) (r : ℕ) (C : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ f, B.Invariant r f → (∀ k i, |f ((G k).atRoot i)| ≤ C) →
      |(G j).avg f - B.eval μ r f| < ε := by
  have ht : Tendsto (fun j => ∑ t ∈ (hf r).toFinset,
      |B.freq (G j) r t - μ r t| * C) atTop (𝓝 0) := by
    have ht (t : B.Kind r) := (((h r t).sub_const (μ r t)).abs).mul_const C
    simpa using tendsto_finsetSum (hf r).toFinset (fun t _ => ht t)
  filter_upwards [ht.eventually (gt_mem_nhds he)] with j hj
  exact fun _ hi hb => (uniform_bound h (hf r) j hi hb).trans_lt hj

theorem tendsto (h : B.Converges G μ) (hf : B.FiniteTypes G) {f : A → ℝ} (hi : B.Invariant r f) :
    Tendsto (fun j => (G j).avg f) atTop (𝓝 (B.eval μ r f)) := by
  rw [finite_eval h (hf r)]
  simp_rw [finite_avg (hf r) hi]
  exact tendsto_finsetSum _ fun t _ => (h r t).mul_const _

/-- Finitely many ball types follow from any finite encoding separating them. -/
theorem codes {D : Type} [Finite D] (c : ∀ j, (G j).I → D)
    (hc : ∀ j i j' i', c j i = c j' i' →
      (B.iso r).r ((G j).atRoot i) ((G j').atRoot i')) :
    (B.types G r).Finite := by
  have hn : Nonempty (G 0).I := by
    by_contra he
    let _ := not_nonempty_iff.mp he
    have hh := (G 0).law.one
    simp only [Fintype.sum_empty,zero_ne_one] at hh
  let _ : Nonempty (B.Kind r) := ⟨B.kind r ((G 0).atRoot (Classical.choice hn))⟩
  let f : (Σ j, (G j).I) → D := fun p => c p.1 p.2
  let a : (Σ j, (G j).I) → B.Kind r := fun p => B.kind r ((G p.1).atRoot p.2)
  let g := Function.extend f a (fun _ => Classical.arbitrary (B.Kind r))
  have he : Function.FactorsThrough a f := by
    intro x y h
    exact Quotient.sound (hc _ _ _ _ h)
  apply (Set.finite_range g).subset
  rintro t ⟨p,rfl⟩
  exact ⟨f p,he.extend_apply _ p⟩

end Balls
end
end Cycles

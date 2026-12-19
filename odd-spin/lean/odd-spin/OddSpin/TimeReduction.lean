module
public import OddSpin.Attainment

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Moment
noncomputable section
open Heat Clock

/-! # Reduction of Lemma 12.1 to uniform weak-interaction estimates
An approximate supporting plane at a single reference mark suffices.
No derivative of the choice of test at the maximum is taken.
-/

variable {H : Space} {D : Set (Box H)} {k : ℕ} {c : ℝ}
  {x v : Box H} {G : Box H → Box H → ℝ}

structure Arena (D : Set (Box H)) (τ : Warp → Box H → Box H) : Prop where
  compact : Precompact D
  profile : ∀ x ∈ D, CDF (pair x)
  cube : ∀ x ∈ D, Cube x
  act : Acts D τ
  power : ∀ x ∈ D, ∀ k : ℕ, 0 < k → x^k ∈ D
  reveal : ∀ m q : ℝ, m ∈ Ioo (0:ℝ) 1 → q ∈ Ioo (0:ℝ) 1 →
    ∃ y ∈ D, pair y = Replica.plateau m q

structure ContinuousGame (D : Set (Box H)) (G : Box H → Box H → ℝ) : Prop where
  cong : ∀ v ∈ D, ∀ y w, y ∈ D → w ∈ D → Same y w → G v y = G v w
  reg : ∀ x ∈ D, Regular D (G x)

def TestAt (D : Set (Box H)) (G : Box H → Box H → ℝ) (k : ℕ)
    (q : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ v ∈ D, pair v = q ∧ ∀ y ∈ D, G v y ≤ G v (v^k) + d

def DiagonalBound (D : Set (Box H)) (G : Box H → Box H → ℝ) (k : ℕ)
    (c d : ℝ) :=
  ∀ x ∈ D, |G x (x^k) - Heat.cost k c (pair x)| ≤ d

variable {τ : Warp → Box H → Box H} {d : ℝ}
  {F : ℝ → Box H → Box H → ℝ} {y : ℝ → Box H} {r : ℝ → ℝ}

lemma dense_error (A : Reference k) (hx : Chosen D G x (x^k))
    (hd : DiagonalBound D G k A.c d) (ht : TestAt D G k A.star d) :
    Heat.cost k A.c (pair x) ≤ Heat.cost k A.c A.star + 3*d := by
  obtain ⟨v,hv,he,hu⟩ := ht
  obtain ⟨w,hw,hg⟩ := hx.best v hv
  have h' := (abs_le.mp (hd v hv)).2
  rw [he] at h'
  linarith only [h',hg,hu _ hw,(abs_le.mp (hd _ hx.left)).1]

theorem locate (A : Reference k) (hk : 0 < k) (hD : Arena D τ)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ a in 𝓝[>] 0, ContinuousGame D (F a) ∧ Chosen D (F a) (y a) ((y a)^k) ∧
      Osc D τ k A.c (F a) (r a) ∧ DiagonalBound D (F a) k A.c (r a) ∧
      TestAt D (F a) k A.star (r a)) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun a => (A.mark (pair (y a))).val) (𝓝[>] 0) (𝓝 A.m.val) ∧
      ∀ᶠ a in 𝓝[>] 0, 0 ≤ δ a ∧ Near (y a) (A.mark (pair (y a))).val A.q (δ a) := by
  have hp := h.mono fun _ h' => hD.profile _ h'.2.1.left
  have ht : Tendsto (fun a => Heat.cost k A.c (pair (y a))) (𝓝[>] 0) (𝓝 (Heat.cost k A.c A.star)) := by
    have hu := (hr.const_mul 3).const_add (Heat.cost k A.c A.star)
    rw [mul_zero,add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hp.mono fun _ h' => A.minimum hk h'.toProfile) ?_
    filter_upwards [h] with a h' using dense_error A h'.2.1 h'.2.2.2.1 h'.2.2.2.2
  exact A.no_plateau hk hp hr ht (h.mono fun _ h' => h'.2.1.movable A.hc.le
    (fun _ hy => (hD.profile _ hy).toProfile) hD.act h'.1.cong hD.compact
    (h'.1.reg _ h'.2.1.left) h'.2.2.1)

end
end OddSpin.Moment


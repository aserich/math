module
public import OddSpin.WeakGame

@[expose] public section
open MeasureTheory Filter Topology Set
namespace OddSpin.Moment
noncomputable section
open Heat Clock

/-! # Convergence on both plateaux

Only a single reference test is needed. The support inequality for the star
turns the pair comparison at that test into a bound on the whole maximum. -/

variable {H : Space} {k : ℕ} {a c C L : ℝ} {D : Set (Box H)}
  {τ : Warp → Box H → Box H} {S : Box H → ℝ} {R : Box H → Box H}

def ReferenceTest (A : Reference k) (D : Set (Box H)) (R : Box H → Box H) (d : ℝ) :=
  ∀ x ∈ D, pair x = A.star → distAt x (R (x^k)) 0 ≤ d

structure Input (A : Reference k) (D : Set (Box H)) (a : ℝ) (S : Box H → ℝ)
    (R : Box H → Box H) (x : Box H) : Prop where
  mark : ∀ y ∈ D, R y ∈ D
  fixed : Same (R (x^k)) x
  tangent : SupPlane D A.c a S R
  maximizer : Chosen D (game k A.c a S) x (x^k)
  cont : ContinuousGame D (game k A.c a S)

lemma test_of_reference (A : Reference k) (ha : Small a) (hk : 0 < k)
    (hD : Arena D τ) (hr : ∀ y ∈ D, R y ∈ D) (hp : SupPlane D A.c a S R)
    (ht : ReferenceTest A D R (C*a^2)) :
    TestAt D (game k A.c a S) k A.star (|A.c/2| * (2*C+6)*a^2) := by
  obtain ⟨x,hx,he⟩ := hD.reveal _ _ A.hm A.hq
  have hz := hD.power _ hx k hk
  exact ⟨x,hx,he,fun _ hy => game_point ha hD.cube hp hx hz
    (hD.cube _ (hr _ hz)) (ht x hx he) hy⟩

lemma eventually_small : ∀ᶠ a in 𝓝[>] (0:ℝ), Small a := by
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2) : ∀ᶠ a in 𝓝 (0:ℝ), a < 1/2).filter_mono
      nhdsWithin_le_nhds] with a ha ha' using ⟨ha,ha'.le⟩

theorem locate_of_weak (A : Reference k) (hk : 0 < k) (hD : Arena D τ)
    (hs : ShiftEst D τ L) (hC : 0 ≤ C)
    {V : ℝ → Box H → ℝ} {U : ℝ → Box H → Box H} {x : ℝ → Box H}
    (h : ∀ᶠ a in 𝓝[>] 0, Input A D a (V a) (U a) (x a) ∧
      SiteEst D A.c a C (V a) ∧ ReferenceTest A D (U a) (C*a^2)) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun a => (A.mark (pair (x a))).val) (𝓝[>] 0) (𝓝 A.m.val) ∧
      ∀ᶠ a in 𝓝[>] 0, 0 ≤ δ a ∧ Near (x a) (A.mark (pair (x a))).val A.q (δ a) := by
  let α := (C+2*|A.c/2|+(k+1)*|A.c/(2*(k+1))|)*L
  let ρ := |A.c/2| * (2*C+6)
  let η := C+3*|A.c/2|+3*|A.c/(2*(k+1))|
  let E := max α (max ρ η)
  have hl : Tendsto (fun a : ℝ => E*a^2) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h₀.pow 2).const_mul E
  apply locate A hk hD (F:=fun a => game k A.c a (V a)) hl
  filter_upwards [h,eventually_small] with a ⟨hi,he,hv⟩ ha
  refine ⟨hi.cont,hi.maximizer,?_,?_,?_⟩
  · intro W d hw v hv w hy
    exact (he.osc ha hC hD hs W d hw v hv w hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show α ≤ E from le_max_left _ _) (sq_nonneg _)) hw.nn)
  · intro v hv
    exact (he.diag ha hD.cube (fun y hy => hD.power _ hy k hk) v hv).trans
      (mul_le_mul_of_nonneg_right (show η ≤ E from le_max_of_le_right (le_max_right _ _))
        (sq_nonneg _))
  · obtain ⟨v,hv,eq,g⟩ := test_of_reference A ha hk hD hi.mark hi.tangent hv
    exact ⟨v,hv,eq,fun w hw => (g w hw).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (show ρ ≤ E from le_max_of_le_right (le_max_left _ _))
        (sq_nonneg _)))⟩

end
end OddSpin.Moment

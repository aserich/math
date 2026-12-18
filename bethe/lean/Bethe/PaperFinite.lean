module
public import Bethe.CycleCriterion
public import Bethe.JointBounds
public import Bethe.SampledCovers
public import Bethe.DegreeFree
public import Bethe.Maximum

@[expose] public section
namespace Bethe.Paper
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W t : ℝ}


open Graph Model Sampled
open scoped Graph.SheetMeasure
variable {G : Graph} {q : ℝ} {d R g : ℕ} (M : Model G)

/-- The finite assertion of Theorem 1 and Corollary 1a. The first
maximum is taken over ordinary vectors with the stated lower bound
at every vertex. Covers include loops and multiple edges. -/
theorem finite_graph (G : Graph) (hq : 1 < q) {b : G.V → ℝ} {w : G.E → ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) :
    let M : Model G := ⟨q-1,b,w,sub_pos.mpr hq,hb,hw⟩
    IsGreatest {z | ∃ x : G.V → ℝ, (∀ i, x i ∈ Set.Icc (1/q) 1) ∧
        G.value (q-1) b w x = z} (G.Bval (q-1) b w) ∧
      G.Bval (q-1) b w ≤ (log (G.Z (q-1) b w) - ∑ e, log (1+w e)) / G.n ∧
      G.Bval (q-1) b w = sInf M.allCovers ∧
      InProb G.draws (fun _ σ => (M.lifted σ).pressure) (G.Bval (q-1) b w) ∧
      InL1 G.draws (fun _ σ => (M.lifted σ).pressure) (G.Bval (q-1) b w) := by
  intro M
  refine ⟨?_,M.random_covers⟩
  have ht (x : G.V → ℝ) : (∀ i, x i ∈ Set.Icc (1/q) 1) ↔ Trial (G:=G) M.c x := by
    simp only [Trial,Allowed,floorProb,M,show 1+(q-1) = q by ring]
  obtain ⟨x,hx⟩ := M.maximum
  refine ⟨⟨x,(ht x).mpr hx.1,hx.2⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact le_B M.hc M.hb M.hw ((ht y).mp hy)

/-- Proposition 6, with a count of vertices whose induced balls
contain an actual cycle and with the exact tilted local beliefs. -/
theorem finite_upper (hd : G.bounded d) (hr : 0 < R) :
    M.pressure ≤ M.bethe + upperC d M.c *
      ((log (2+R:ℝ)/R) ^ (1/4:ℝ) + G.cyclicN (2*R+6)/G.n) ∧
    ∃ (s : ℝ) (hs : 0 ≤ s), s ≤ 2*eps R ∧
      (∀ i, (M.tilt s hs).b i = M.b i + s) ∧
      (∀ e, (M.tilt s hs).w e = exp s * M.w e) ∧
      (∀ i, Allowed M.c (((M.tilt s hs).joint univ ∅).E (vertexBit i))) ∧
      M.pressure - upperC d M.c * (eps R + G.cyclicN (2*R+6)/G.n) ≤
        (M.tilt s hs).jointLocal := by
  rw [cyclicN_eq]
  obtain ⟨ha,s,hs,hb,hu⟩ := M.joint_upper hd hr
  refine ⟨ha,s,hs,hb,fun _ => rfl,fun _ => rfl,fun i => ?_,hu⟩
  rw [joint_site];exact (M.tilt s hs).plus_allowed i _ _

/-- Lemma 7. The conditional expectation is identified by its
literal event ratio. F is the set of free edges and H the set of
forced-open edges. -/
theorem separator {η : ℝ} {F H : Finset G.E} {e : G.E} {i : G.V}
    (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η) (hr : 0 < R)
    (he : e ∈ F) (hh : Disjoint F H)
    (hp : 0 < (M.joint univ ∅).E fun z => if z.1 \ F = H then 1 else 0)
    (h : i ∉ G.ball (G.left e) (R+1)) :
    (∀ f, (M.joint F H).E f =
      (M.joint univ ∅).E (fun z => if z.1 \ F = H then f z else 0) /
      (M.joint univ ∅).E (fun z => if z.1 \ F = H then 1 else 0)) ∧
    0 ≤ jointCov (M.joint F H) e (vertexBit i) ∧
    jointCov (M.joint F H) e (vertexBit i) ≤
      2 * coeff M.c / (η*R) * jointCov (M.joint F H) e jointSum :=
  ⟨M.joint_conditional hh hp,M.joint_separator hη hη' hb hr he hh h⟩

/-- Proposition 10. The denominator equals R below q = 2 and its
square root at q = 2. There is no degree parameter in the constant. -/
theorem free_wired (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W) (hr : 0 < R) :
    0 ≤ M.pressure - M.bethe ∧ M.pressure - M.bethe ≤
    freeC M.c W * (log (2+R:ℝ)/(if M.c < 1 then (R:ℝ) else sqrt (R:ℝ)) + G.cyclicN R/G.n) := by
  rw [cyclicN_eq];exact M.degree_free hc hW hw hr

/-- Corollary 10a. The equality even holds for a disconnected forest. -/
theorem forest (h : ¬G.cyclic univ) : M.pressure = M.bethe := by
  obtain ⟨d,hd⟩ := G.degree_cap
  have hz (R : ℕ) : G.cyclicN R = 0 := by
    have hh : univ.filter (fun v => G.cyclic (G.ball v R)) = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨n,C,_⟩ := (mem_filter.mp hv).2
      exact h ⟨n,C,fun i => mem_univ _⟩
    simp [cyclicN,hh]
  have hl : Tendsto (fun r => M.bethe + upperC d M.c * eps r) atTop (𝓝 M.bethe) := by
    simpa using (eps_limit.const_mul (upperC d M.c)).const_add M.bethe
  refine le_antisymm (ge_of_tendsto hl ?_) M.lower_bound
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  simpa only [hz,zero_div,add_zero,eps] using (finite_upper M hd hr).1

theorem girth (hg : 3 ≤ g) (ht : ∀ n, G.Cycle n → g ≤ n) :
    0 ≤ M.pressure - M.bethe ∧
    (G.bounded d → M.pressure - M.bethe ≤
      3 * (upperC d M.c + log (1+M.c)) * (log (g:ℝ)/g)^(1/4:ℝ)) ∧
    (M.c ≤ 1 → 0 ≤ W → M.Capped W → M.pressure - M.bethe ≤
      7 * freeC M.c W * (log (2+g:ℝ)/(if M.c < 1 then (g:ℝ) else sqrt (g:ℝ)))) := by
  have hs := girth_iff.mpr ht
  exact ⟨sub_nonneg.mpr M.lower_bound,fun hd => M.girth_bound hd hg hs,
    fun hc hW hw => (M.girth_free hc hW hw hg hs).2⟩

end
end Bethe.Paper

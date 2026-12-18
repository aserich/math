module
public import Selection.Spec

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Patch local strict majorants by addition. The admissibility property can
    describe scalar bounds or expectations of centered continuous tests. -/
theorem compact_majorant {X : Type} [TopologicalSpace X] [CompactSpace X]
    {G : X → ℝ} (hG : Continuous G) (P : (X → ℝ) → Prop) (hz : P (fun _ => 0))
    (ha : ∀ f g, P f → P g → P (fun x => f x + g x))
    (hl : ∀ x, 0 ≤ G x → ∃ f : X → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧ P f ∧ G x < f x) :
    ∃ f, P f ∧ ∀ x, G x ≤ f x := by
  let I := {f : X → ℝ // Continuous f ∧ (∀ y, 0 ≤ f y) ∧ P f}
  let U := fun i : I => {x | G x < i.val x}
  have ho : ∀ i, IsOpen (U i) := fun i => isOpen_lt hG i.property.1
  have hc : IsCompact {x | 0 ≤ G x} := (isClosed_le continuous_const hG).isCompact
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho (by
    intro x hx
    obtain ⟨f,hf,hn,hp,hx'⟩ := hl x hx
    exact Set.mem_iUnion.mpr ⟨⟨f,hf,hn,hp⟩,hx'⟩)
  have he (t : Finset I) : P (fun x => ∑ i ∈ t, i.val x) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa only [sum_empty] using hz
    | @insert i t hi ih =>
      simp only [sum_insert hi]
      exact ha _ _ i.property.2.2 ih
  refine ⟨_,he s,fun x => ?_⟩
  rcases _root_.le_total (G x) 0 with hx|hx
  · exact hx.trans (sum_nonneg fun i _ => i.property.2.1 x)
  obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact (le_of_lt (show G x < i.val x from hx')).trans
    (single_le_sum (f := fun j : I => j.val x) (fun j _ => j.property.2.1 x) hi)

/-- Transfer a compact separation argument to a parameterized family. -/
theorem compact_modulus {X : Type} [TopologicalSpace X] [CompactSpace X]
    {Ω : Type} (A : Ω → X) (d : Ω → ℝ)
    {G : X → ℝ} (hG : Continuous G)
    (hl : ∀ x, 0 ≤ G x → ∃ f : X → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧
      0 < f x ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ w, f (A w) ≤ c * d w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, G (A w) ≤ C * d w := by
  let P := fun F : X → ℝ => ∃ c : ℝ, 0 ≤ c ∧ ∀ w, F (A w) ≤ c * d w
  have hz : P (fun _ => 0) := ⟨0,le_rfl,fun _ => by simp⟩
  have ha (f g : X → ℝ) (hf : P f) (hg : P g) : P (fun x => f x + g x) := by
    obtain ⟨c,hc,h⟩ := hf
    obtain ⟨b,hb,k⟩ := hg
    exact ⟨c+b,add_nonneg hc hb,fun w => by rw [add_mul];exact add_le_add (h w) (k w)⟩
  suffices hh : ∃ f, P f ∧ ∀ x, G x ≤ f x by
    obtain ⟨f,⟨c,hc,h⟩,k⟩ := hh
    exact ⟨c,hc,fun w => (k _).trans (h w)⟩
  refine compact_majorant hG P hz ha fun x hx => ?_
  obtain ⟨f,hf,hn,hx',c,hc,he⟩ := hl x hx
  let m := (G x + 1) / f x
  have hm : 0 < m := div_pos (by linarith) hx'
  refine ⟨fun y => m * f y,continuous_const.mul hf,fun y => mul_nonneg hm.le (hn y),
    ⟨m*c,mul_nonneg hm.le hc,fun w => ?_⟩,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (he w) hm.le
  change G x < m * f x
  rw [show m * f x = G x + 1 from div_mul_cancel₀ _ hx'.ne']
  exact lt_add_one _

end
end Selection

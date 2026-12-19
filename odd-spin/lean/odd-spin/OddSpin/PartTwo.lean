module
public import OddSpin.PhysicalLimit
public import OddSpin.DenseStability
public import OddSpin.UniformPhase

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Statement
noncomputable section
open OddSpin.Layer OddSpin.Tree OddSpin.Physical OddSpin.Moment

/-!
Theorems 2 and 3 and Corollary 1.1.

Here p is always the arity, not the number of partners. We use
λ = b²/a², β = artanh a and the normalized graph pressure (1.2).
The conclusions do not take a convergence, attainment, or stability
hypothesis. The quantitative perturbation theorem with a variable
exponent is OneStep.separation.
-/

/-- The fair-sign pressure at every small but fixed positive amplitude.
The minimization on the right is over actual cavity fixed points. -/
theorem cavity_pressure (p : ℕ) (hp : 2 ≤ p) {b a : ℝ} (hb : 0 < b) (ha : Tiny a) :
    ∃ x, LeastFixed (p-1) (p*b^2) a x ∧
      Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop
        (𝓝 (game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)))) := by
  obtain _|k := p
  · omega
  obtain ⟨x,hx,hf⟩ := Link.physical_equilibrium (k:=k) (by omega) hb ha
  have hc : 0 < (k+1:ℝ)*b^2 := by positivity
  simp only [Nat.cast_succ,Nat.add_sub_cancel]
  exact ⟨x,hx.transfer hc ha (by omega) hx.2.left (fun _ => .rfl),hf⟩

/-- Theorem 3. Phase.exact contains the fixed-point equation,
minimality, and the graph limit. Phase.moments gives L² convergence
at each fixed positive order. -/
theorem directing_phase (p : ℕ) (hp : 3 ≤ p) :
    ∃ b m₀ v m z, Phase p b m₀ v m z := by
  obtain _|k := p
  · omega
  have hk : 2 ≤ k := by omega
  obtain ⟨A⟩ := Heat.find_reference hk
  let b := temperatureScale A
  have hc := A.hc
  have hb : 0 < b := by unfold b temperatureScale; positivity
  have h : (k+1:ℝ)*b^2 = A.c := by
    unfold b temperatureScale
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨b,A.m,A.v,realize_phase hk A ?_⟩
  filter_upwards [tiny_eventually] with a ha
  exact h ▸ Link.physical_equilibrium (k:=k) (by omega) hb ha

/-- Theorem 3 in the same two-uniform model used by the
conditional separation theorem, including the limiting graph
pressure evaluated at this particular minimizing fixed point. -/
theorem exact_one_step (p : ℕ) (hp : 3 ≤ p) :
    ∃ b m₀ v m X, Literal.ExactPhase p b m₀ v m X := by
  obtain ⟨b,m₀,v,m,z,h⟩ := directing_phase p hp
  exact ⟨b,m₀,v,m,Literal.realize_phase (by omega) h⟩

/-- The gap is witnessed by an actual measurable function of two
independent uniforms. Its competitor is evaluated on the same mesh.
The outer infimum below runs over *all* finite lists of mesh levels. -/
theorem one_step_witness (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∃ cs > (0:ℝ), ∃ ce > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∃ (m : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (X Y : Literal.Mark),
      Literal.Symmetric X ∧
      Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop
        (𝓝 (Literal.J (X.one hm) p b a)) ∧
      Literal.J (Y.one hm) p b a ≤ Literal.J (X.one hm) p b a -
        cs*a^((12:ℝ)-8/p) + ce*a^12 ∧
      Literal.unrestricted p b a ≤ Literal.J (Y.one hm) p b a ∧
      Literal.J (Y.one hm) p b a < Literal.J (X.one hm) p b a := by
  obtain ⟨b,_,_,m,X,h⟩ := exact_one_step p h₃
  obtain ⟨cs,hcs,ce,hce,ht⟩ := h.gap hp h₃
  refine ⟨b,h.strength,cs,hcs,ce,hce,?_⟩
  filter_upwards [ht,h.exact] with a ht' he
  obtain ⟨hm,Y,hY⟩ := ht'
  obtain ⟨_,_,hs,_,_,_,hf⟩ := he
  exact ⟨m a,hm,X a,Y,hs,hf,hY⟩

/-- Corollary 1.1, for an entire punctured neighbourhood. -/
theorem strict_separation (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < b^2/a^2 ∧ 0 < Real.artanh a ∧
      ∃ f : ℝ, Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
        Literal.unrestricted p b a < f := by
  obtain ⟨b,hb,_,_,_,_,ht⟩ := one_step_witness p hp h₃
  refine ⟨b,hb,?_⟩
  filter_upwards [ht,tiny_eventually] with a ht' ha
  obtain ⟨_,_,_,_,_,hf,_,hl,hu⟩ := ht'
  have := ha.1
  exact ⟨by positivity, Real.artanh_pos ha.open, _,hf,hl.trans_lt hu⟩

/-- A finite parameter point, with the same b in the temperature
scaling and in the cost of the mesh trial. -/
theorem strict_at_finite_parameters (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∃ a ∈ Set.Ioo (0:ℝ) 1, ∃ f : ℝ,
      Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
      Literal.unrestricted p b a < f := by
  obtain ⟨b,hb,h⟩ := strict_separation p hp h₃
  obtain ⟨a,ha,_,_,hf⟩ := (tiny_eventually.and h).exists
  exact ⟨b,hb,a,ha.open,hf⟩

end
end OddSpin.Statement

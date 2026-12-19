module
public import OddSpin.PhaseReal

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # From the limiting game to an actual phase

The only interface with the finite-graph argument used in this part is
'Attained'. It requires a limiting pressure on the literal graph model,
and a minimizing equilibrium, for the weak fair-sign family.
-/
open Set OneStep Moment Physical

def Attained (k : ℕ) (c b a : ℝ) :=
  ∃ x, Solution k c a x ∧ Tendsto (normalized (k+1) (b^2/a^2) (Real.artanh a))
    atTop (𝓝 (game k c a (S c a) x (x^k)))

structure Phase (p : ℕ) (b m₀ v : ℝ) (m : ℝ → ℝ) (z : ℝ → Directing) : Prop where
  strength : 0 < b
  interior : m₀ ∈ Ioo (0:ℝ) 1
  positive : 0 < v
  exponent : Tendsto m (𝓝[>] 0) (𝓝 m₀)
  exact : ∀ᶠ a : ℝ in 𝓝[>] 0, m a ∈ Ioo (0:ℝ) 1 ∧
    LeastFixed (p-1) (p*b^2) a (symmetric (m a) (z a)) ∧
    Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop
      (𝓝 (OneStep.J (Tree.generate (z a)) 0 p b a (m a)))
  moments : ∀ j, 1 ≤ j → Tendsto (fun a =>
    error (Tree.generate (z a)) (gaussianMoment m₀ v) j) (𝓝[>] (0:ℝ)) (𝓝 0)

def temperatureScale {k : ℕ} (A : Heat.Reference k) := Real.sqrt (A.c / (k+1:ℝ))

theorem realize_phase {k : ℕ} (hk : 2 ≤ k) (A : Heat.Reference k)
    (h : ∀ᶠ a in 𝓝[>] 0, Attained k A.c (temperatureScale A) a) :
    ∃ m z, Phase (k+1) (temperatureScale A) A.m A.v m z := by
  have hc := A.hc
  have hp : A.c = (↑(k+1:ℕ) : ℝ) * temperatureScale A ^ 2 := by
    rw [temperatureScale,Real.sq_sqrt (by positivity)]
    push_cast; field_simp
  have hb : 0 < temperatureScale A := by unfold temperatureScale; positivity
  unfold Attained at h
  obtain ⟨x,hx⟩ := choose_eventually h
  obtain ⟨m,z,_,ht,he,hj⟩ := project_one A hk x (hx.mono fun _ h => h.1)
  refine ⟨m,z,hb,A.hm,A.hv,ht,?_,hj⟩
  filter_upwards [he,hx,tiny_eventually] with a he' hx' ha
  have ht := hx'.1.transfer hc ha (by omega) (sym_mem he'.1 _) he'.2.2
  rw [Nat.add_sub_cancel,←hp,←evaluate_same ha he'.1 (by omega) hp hx'.1.2.left he'.2.2]
  exact ⟨he'.1,ht,hx'.2⟩

theorem Phase.separation {p : ℕ} {b m₀ v : ℝ} {m : ℝ → ℝ} {z : ℝ → Directing}
    (h : Phase p b m₀ v m z) (hp : Odd p) (h₃ : 3≤p) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Physical.Separates p b a :=
  strict_of_phase (X:=fun a => Tree.generate (z a)) hp h₃ h.strength
    ⟨h.interior,h.positive,h.exponent,fun j hj => h.moments j hj.1⟩
    (h.exact.mono fun _ h' => h'.2.2)


end
end OddSpin.Layer

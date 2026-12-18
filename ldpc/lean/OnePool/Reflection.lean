module
public import OnePool.DirectLists

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density


def reflected (x : Belief) := lawOf fair (push (av x) (permute flip))

theorem reflected_av (x : Belief) {f : Bias → ℝ} (hf : Continuous f) :
    av (reflected x) f = av x (f ∘ permute flip) := by
  have h := (av_mean x).map (permute_ct flip)
  exact av_lawOf fair (UnitEval.of_rules h.toRules h.pos h.unit) hf

def symmetricPart (x : Belief) := chord fair x (reflected x) (1/2)

theorem part_symmetry (x : Belief) : SymmetricLaw (symmetricPart x) := by
  intro f hf
  have hs : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have ht := hf.comp (permute_ct flip)
  have he : f ∘ permute flip ∘ permute flip = f := by
    funext p
    have hh : permute flip (permute flip p) = p :=
      Selection.Dist.ext fun i => by cases i <;> rfl
    simp only [Function.comp_apply,hh]
  unfold symmetricPart
  rw [chord_eval fair _ _ hs ht,chord_eval fair _ _ hs hf,reflected_av x ht,reflected_av x hf,
    Function.comp_assoc,he]
  ring

theorem even_part (x : Belief) (n : ℕ) :
    moment (symmetricPart x) n = moment x n := by
  have hs : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have he : (fun p => mon n (mag p)) ∘ permute flip = fun p => mon n (mag p) := by
    funext p
    simp only [Function.comp_apply,flip_mag,mon,pow_mul,neg_sq]
  rw [symmetricPart,moment_chord _ _ _ hs]
  unfold OnePool.moment
  rw [reflected_av x (mon_ct n),he]
  ring

theorem Scheme.symmetrization {A R : Type} [Fintype A] [Fintype R]
    (P : Scheme A R) (L : A → Rate Bool) (hc : ∀ i, Chan (L i) 2) (x : Belief) :
    P.J L (symmetricPart x) = P.J L x := by
  have ht (i : ℕ) (u : Belief) : kernel i (symmetricPart x) u = kernel i x u := by
    refine (kernel_series _ _ _).unique ((kernel_series _ _ _).congr_fun fun n => ?_)
    rw [even_part]
  have hw (i : ℕ) : checkCost i (symmetricPart x) = checkCost i x := by
    refine (cost_series _ _).unique ((cost_series _ _).congr_fun fun n => ?_)
    rw [even_part]
  apply sub_eq_zero.mp
  rw [P.J_diff L hc]
  simp only [ht,hw,sub_self,mul_zero,Selection.Dist.const]

namespace Repeated
variable {d m k : ℕ} [NeZero d] [NeZero k]
  (v : Fin k → Fin d) (w : Fin k → Fin m) (L : Fin d → Rate Bool)

theorem symmetric_best (hc : ∀ i, Chan (L i) 2) :
    ∃ x, SymmetricLaw x ∧ ∀ y, paperJ v w L y ≤ paperJ v w L x := by
  have hn : (Set.univ : Set Belief).Nonempty := ⟨pureLaw fair,Set.mem_univ _⟩
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMaxOn hn
    ((scheme v w).J_ct L hc).continuousOn
  refine ⟨symmetricPart x,part_symmetry x,fun y => ?_⟩
  rw [J_units,J_units,(scheme v w).symmetrization L hc]
  exact div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left (h (Set.mem_univ y)) (Nat.cast_nonneg d)) _)
    (log_nonneg (by norm_num))

end Repeated
end Codes.Density

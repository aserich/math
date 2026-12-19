module
public import Planting.Variance

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

/-- Condition on no cycles through half-length h. Uniform and planted
instance laws have exactly the same null sequences. -/
theorem planting (r s d h : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s)
    (hd : 2 ≤ d) (sub : (d:ℝ) < cutoff r s) :
    (sizes r s d).NeBot ∧
    (∀ᶠ n in sizes r s d, (allowed n (d*n/(r+s)) d (r+s) h).Nonempty ∧
      0 < avgZ r n (d*n/(r+s)) d (r+s) h) ∧
    (∀ E : ∀ n, Instance d (r+s) n → Prop,
      Tendsto (fun n => uniformLaw h (E n)) (sizes r s d) (𝓝 0) ↔
      Tendsto (fun n => plantedLaw r h (E n)) (sizes r s d) (𝓝 0)) ∧
    Tendsto (fun n => av (allowed n (d*n/(r+s)) d (r+s) h)
      (fun e => density r h e^2)) (sizes r s d) (𝓝 (ratioConstant d (r+s) h)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in sizes r s d,
      uniformLaw h (fun e : Instance d (r+s) n => socketSolutions r e = 0 ∨
        B < |log (socketSolutions r e) - log (avgZ r n (d*n/(r+s)) d (r+s) h)|) < ε) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  rw [← second_formula P]
  exact ⟨indices_ne P, positive_support P h, contiguous P sub h,
    second_moment P sub h, fun _ hε => log_tight P sub h hε⟩

/-- Two counts on the very same wiring. The probability of a zero denominator
is included in the error. The planted laws are compared after forgetting the labels. -/
theorem same_instance (r s r' s' d h : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hr' : 0 < r') (hs' : 0 < s') (hk : 3 ≤ r+s) (hd : 2 ≤ d) (eql : r+s = r'+s')
    (sub : (d:ℝ) < cutoff r s) (sub' : (d:ℝ) < cutoff r' s') :
    let F := sizes r s d ⊓ sizes r' s' d
    F.NeBot ∧
    Tendsto (fun n => av (allowed n (d*n/(r+s)) d (r+s) h)
      (fun e => (density r h e - density r' h e)^2)) F (𝓝 0) ∧
    Tendsto (fun n => plantedTV r r' h n d (r+s)) F (𝓝 0) ∧
    (∀ᶠ n in F, IsGreatest {v | ∃ E : Instance d (r+s) n → Prop,
      |plantedLaw r h E - plantedLaw r' h E| = v} (plantedTV r r' h n d (r+s))) ∧
    (∀ η : ℝ, 0 < η → Tendsto (fun n => uniformLaw h (fun e : Instance d (r+s) n =>
      density r' h e = 0 ∨ η ≤ |density r h e / density r' h e - 1|)) F (𝓝 0)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  let Q : Params r' s' d := ⟨hr',hs',hk.trans_eq eql,hd⟩
  refine ⟨jointly_admissible P eql,common_fluctuations P Q eql sub sub' h,
    tv_limit P Q eql sub sub' h,?_,fun _ hη => ratio_limit P Q eql sub sub' h hη⟩
  have he := positive_support Q h
  rw [← eql] at he
  filter_upwards [(positive_support P h).filter_mono inf_le_left,he.filter_mono inf_le_right]
    with n hn hn'
  exact tv_max r r' h hn.2 hn'.2

/-- Joint probability control of the average over all ordered pairs and
the mean squared marginal error. Valid under both laws. -/
theorem typical (r s d h : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s)
    (hd : 2 ≤ d) (sub : (d:ℝ) < cutoff r s) (t : ℝ) (ht : 0 < t) :
    let E := fun n (e : Instance d (r+s) n) => t ≤ pairError r e ∨ t ≤ siteError r e
    Tendsto (fun n => uniformLaw h (E n)) (sizes r s d) (𝓝 0) ∧
    Tendsto (fun n => plantedLaw r h (E n)) (sizes r s d) (𝓝 0) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  have he := conditional_pairs P sub h ht
  exact ⟨he,(contiguous P sub h _).mp he⟩

end
end Occupy.Statement

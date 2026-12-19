module

public import Capacity.Physical

/-! A single sequence of codes for every channel with common slack.
All quantifiers over the channel come after the choice of the code. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace MAC
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]

namespace Family
variable (A : Family X) (R : ι → ℝ)

def read (s : ℕ) (C : A.Book R s) (W : Ch (Input X)) :=
  A.receive R s C W ((A.net s).rounded (A.U.joint R W))

def Supports (D : Design X) (ρ : ℝ) :=
  A.U.fits R ∧ A.U.works R D ρ

theorem finite {R : ι → ℝ} (hR : ∀ i,0 ≤ R i)
    {D : Design X} {ρ : ℝ} (hA : A.Supports R D ρ) (s : ℕ) :
    ∃ C : A.Book R s, ∀ W : Ch (Input X), D.Interior W R ρ →
      error W (A.encode R s C) (A.read R s C W) ≤ A.plan.error s := by
  obtain ⟨C,hC⟩ := A.plan.available s (A.room hA.1 hR s)
  refine ⟨C,fun W hW ↦ ?_⟩
  rw [read,A.error_eq R s C W]
  exact hC _ (fun S hn ↦ le_trans (by norm_num : (8:ℝ) ≤ 10) (hA.2 W hW S hn))

omit [DecidableEq ι] [∀ i,Fintype (X i)] in
theorem rounds_bound (s : ℕ) : 2^(2^A.rounds s) ≤ A.uses s :=
  (A.plan.size_low s).trans (Nat.le_mul_of_pos_right _ A.U.hB)

end Family

variable [Nonempty ι] (D : Design X) (R : ι → ℝ)

theorem family {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) (hd : 11 ≤ d) (hg : Degree X (positive R) d) :
    ∃ A : Family X, A.U.P.d = d ∧ A.U.thin R ∧ A.Supports R D ρ := by
  obtain ⟨U,hu,_,ht,hf,hw⟩ := choose_shape D R hρ d hd hg
  obtain ⟨F,J,T,hs,hb⟩ := U.P.termination
  exact ⟨⟨U,F,J,T,hs,hb⟩,hu,ht,hf,hw⟩

omit [DecidableEq ι] [Nonempty ι] in
theorem fixed_degree : ∃ d : ℕ, 11 ≤ d ∧ Degree X (positive R) d := by
  obtain ⟨d,_,hg⟩ := degree_exists (X:=X) (positive R) (positive_pos R)
  refine ⟨d+11,by omega,fun i ↦ (hg i).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (positive_pos R i).le

theorem achieve (hR : ∀ i,0 ≤ R i) :
    ∃ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ A : Family X, A.U.P.d = d ∧
      Tendsto A.uses atTop atTop ∧
      (∀ s,2^(2^A.rounds s) ≤ A.uses s) ∧
      (∀ i,Tendsto (fun s ↦ A.rate R s i) atTop (𝓝 (R i))) ∧
      (∀ p : ℕ,Tendsto (fun s ↦ (A.uses s:ℝ)^p*A.plan.error s) atTop (𝓝 0)) ∧
      ∃ C : ∀ s,A.Book R s,∀ s,∀ W : Ch (Input X),D.Interior W R ρ →
        error W (A.encode R s (C s)) (A.read R s (C s) W) ≤ A.plan.error s := by
  obtain ⟨d,hd,hg⟩ := fixed_degree (X:=X) R
  refine ⟨d,fun ρ hρ ↦ ?_⟩
  obtain ⟨A,ha,_,hA⟩ := family D R hρ d hd hg
  choose C hC using A.finite hR hA
  exact ⟨A,ha,A.grows,A.rounds_bound,A.rates hR,A.rapid,C,hC⟩

end MAC
end
end Capacity


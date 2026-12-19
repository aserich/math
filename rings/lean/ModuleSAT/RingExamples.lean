module
public import ModuleSAT.Principal

@[expose] public section
namespace ModuleSAT.FiniteRing
noncomputable section

/-- A nonzero constant coefficient, and a right side sampled uniformly
    in the image. No assumption of cancellation is used. -/
def imageRhs {R : Type} [CommRing R] [Fintype R] (a : R) :=
  (Dist.uniform R).image (fun x => a*x)

theorem multiple {R : Type} [CommRing R] [Fintype R] (a : R) (ha : a ≠ 0)
    (k : ℕ) (hk : 3 ≤ k) :
    A2 (point a) (imageRhs a) k ∧ alpha (point a) (imageRhs a) k = 1 := by
  have hu (x : R) : 0 < Dist.uniform R x := by
    change 0 < (Fintype.card R : ℝ)⁻¹
    positivity
  have hp : 0 < point a a := by rw [point_eq,keep rfl];norm_num
  constructor
  · rintro ⟨z,hz⟩
    have h := hz (fun _ => a) (fun _ => hp)
    exact ha ((mul_one a).symm.trans (((h _ (image_pos.mpr ⟨1,hu 1,rfl⟩)).symm.trans
      (h _ (image_pos.mpr ⟨0,hu 0,rfl⟩))).trans (mul_zero a)))
  rw [alpha_one,first_iff (by omega : 2 ≤ k),not_not]
  refine ⟨0,(AddMonoidHom.mulLeft a).range,⟨⊤,?_⟩,?_⟩
  · intro f hf
    obtain ⟨b,hb,rfl⟩ := image_pos.mp hf
    have he : b = a := by
      by_contra hn
      rw [point_eq,drop hn] at hb
      exact lt_irrefl _ hb
    rw [he,AddSubgroup.map_top]
  rw [targets_le]
  intro f hf b hb
  obtain ⟨x,_,rfl⟩ := image_pos.mp hb
  simp only [map_zero,Finset.sum_const_zero,sub_zero]
  exact ⟨x,rfl⟩

theorem residue {n : ℕ} [NeZero n] (a : ZMod n) (ha : a ≠ 0) (k : ℕ) (hk : 3 ≤ k) :
    beta (point a) (imageRhs a) k = k * Statement.binaryThreshold k ∧
    transition (point a) (imageRhs a) k (k * Statement.binaryThreshold k) := by
  let : IsPrincipalIdealRing (ZMod n) := IsPrincipalIdealRing.of_surjective
    (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
  obtain ⟨hc,hl⟩ := multiple a ha k hk
  exact principal _ _ k hk hc hl

/-- 2x in Z/4Z is never 1. The right sides are uniform on {0,2}. -/
theorem mod_four :
    (¬Function.Surjective (AddMonoidHom.mulLeft (2:ZMod 4))) ∧
    beta (point (2:ZMod 4)) (imageRhs 2) 3 = 3 * Statement.binaryThreshold 3 ∧
    transition (point (2:ZMod 4)) (imageRhs 2) 3 (3 * Statement.binaryThreshold 3) := by
  refine ⟨?_,by simpa using residue (2 : ZMod 4) (by decide) 3 (by decide)⟩
  intro hs
  obtain ⟨x,hx⟩ := hs 1
  exact (by decide : ∀ a : ZMod 4, 2*a ≠ 1) x hx

theorem mod_nine :
    beta (point (3 : ZMod 9)) (imageRhs 3) 4 = 4 * Statement.binaryThreshold 4 ∧
    transition (point (3 : ZMod 9)) (imageRhs 3) 4 (4 * Statement.binaryThreshold 4) := by
  simpa using residue (3 : ZMod 9) (by decide) 4 (by decide)

end
end ModuleSAT.FiniteRing

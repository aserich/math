module
public import ModuleSAT.RingAction
public import ModuleSAT.RingStatement

@[expose] public section
namespace ModuleSAT.FiniteRing
noncomputable section

open Submodule.IsPrincipal
variable {R : Type} [CommRing R] [Fintype R] {P : Dist R} {K J : AddSubgroup R}

/-- The supported coefficient ideal alone needs to be principal.
    The multiplications may have nontrivial kernels and different ranges. -/
theorem disjoint_hull (hP : (Ideal.span P.supp).IsPrincipal)
    (hJ : Attainable (maps P) J) : J ⊓ hull (maps P) ⊥ = ⊥ := by
  obtain ⟨K,hK⟩ := hJ
  let c := generator (Ideal.span P.supp)
  let L := negligible (Ideal.span (J : Set R))
  have hp : Pairing (maps P) (L.comap (AddMonoidHom.mulLeft c)) L := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := image_pos.mp hf
    obtain ⟨u,hu⟩ := (mem_iff_generator_dvd (Ideal.span P.supp)).mp
      (Ideal.subset_span (show r ∈ P.supp from hr))
    have hi := faithful_factor hK (generator_mem (Ideal.span P.supp)) hr hu
    ext x
    change r*x ∈ L ↔ c*x ∈ L
    rw [show r = c*u from hu,mul_comm c u,mul_assoc]
    exact ⟨negligible_cancel hi,fun h => negligible_mul h u⟩
  apply le_bot_iff.mp
  rintro x ⟨hx,h⟩
  obtain ⟨u,hu,he⟩ := hull_min bot_le hp h
  exact AddSubgroup.mem_bot.mpr (hu x (Ideal.subset_span hx) he)

theorem principal_threshold (Q : Dist R) (k : ℕ) (hk : 3 ≤ k)
    (hc : A2 P Q k) (ha : alpha P Q k = 1) (hP : (Ideal.span P.supp).IsPrincipal) :
    beta P Q k = k * Statement.binaryThreshold k := by
  have hn := (no_constant P Q k).mp hc
  have hl := (positive P Q k hk hc).mpr ha
  rw [Statement.threshold_eq] at hl
  rw [beta,Statement.threshold_eq,Statement.binary_eq (by omega : 2 ≤ k),
    disjoint_test hn hk ((critical_positive hn hk).mp hl) (fun _ => disjoint_hull hP)]

/-- Principal rings, including non-unit coefficients. The scalar threshold
    is in the maximum-of-potential normalization in ExtremalStatement. -/
theorem principal [IsPrincipalIdealRing R] (P Q : Dist R) (k : ℕ) (hk : 3 ≤ k)
    (hc : A2 P Q k) (ha : alpha P Q k = 1) :
    beta P Q k = k * Statement.binaryThreshold k ∧
    transition P Q k (k * Statement.binaryThreshold k) := by
  have he := principal_threshold Q k hk hc ha (by infer_instance)
  exact ⟨he,he ▸ (sharp P Q k hk hc ha).2⟩

end
end ModuleSAT.FiniteRing

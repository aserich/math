module
public import ModuleSAT.RingModel
public import ModuleSAT.Nononto
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section
namespace ModuleSAT.FiniteRing
noncomputable section

variable {R : Type} [CommRing R] {I : Ideal R} {u v c r x : R}

def faithfulOn (I : Ideal R) (u : R) := ∀ y ∈ I, u * y = 0 → y = 0

theorem faithfulOn.mul (hu : faithfulOn I u) (hv : faithfulOn I v) :
    faithfulOn I (u*v) :=
  fun y hy h => hv y hy (hu _ (I.mul_mem_left v hy) ((mul_assoc _ _ _).symm.trans h))

/-- The elements killed by some scalar that is injective on I. -/
def negligible (I : Ideal R) : AddSubgroup R where
  carrier := {x | ∃ u, faithfulOn I u ∧ u * x = 0}
  zero_mem' := ⟨1,fun y _ h => by simpa using h,mul_zero _⟩
  add_mem' := by
    rintro x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
    refine ⟨u*v,hu.mul hv,?_⟩
    rw [mul_add,mul_assoc u v y,hy,mul_zero,mul_comm u v,mul_assoc,hx,mul_zero,add_zero]
  neg_mem' := by
    rintro x ⟨v,hv,h⟩
    exact ⟨v,hv,by rw [mul_neg,h,neg_zero]⟩

theorem negligible_mul (hx : x ∈ negligible I) (v : R) : v*x ∈ negligible I := by
  obtain ⟨u,hu,h⟩ := hx
  exact ⟨u,hu,by rw [mul_left_comm,h,mul_zero]⟩

theorem negligible_cancel (hu : faithfulOn I u) (h : u*x ∈ negligible I) :
    x ∈ negligible I := by
  obtain ⟨v,hv,h⟩ := h
  exact ⟨v*u,hv.mul hu,by rw [mul_assoc,h]⟩

variable [Fintype R] {P : Dist R} {K J : AddSubgroup R}

theorem generator_action (hK : Common (maps P) K J) (hc : c ∈ Ideal.span P.supp)
    (hx : x ∈ K) : c * x ∈ Ideal.span (J : Set R) := by
  induction hc using Submodule.span_induction with
  | mem a ha =>
    refine Ideal.subset_span (show a*x ∈ J from ?_)
    rw [← hK (AddMonoidHom.mulLeft a) (image_pos.mpr ⟨a,ha,rfl⟩)]
    exact AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩
  | zero => rw [zero_mul];exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul];exact add_mem ha hb
  | smul a b _ hb => rw [smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hb

/-- If r = c*u and c generates the supported coefficient ideal then u acts
    surjectively, hence injectively, on the ideal spanned by any common image. -/
theorem faithful_factor (hK : Common (maps P) K J) (hc : c ∈ Ideal.span P.supp)
    (hr : 0 < P r) (he : r = c*u) : faithfulOn (Ideal.span (J : Set R)) u := by
  let I := Ideal.span (J : Set R)
  have hs : ∀ y ∈ I, ∃ z ∈ I, u*z = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem a ha =>
      change a ∈ J at ha
      rw [← hK (AddMonoidHom.mulLeft r) (image_pos.mpr ⟨r,hr,rfl⟩)] at ha
      obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp ha
      refine ⟨c*x,generator_action hK hc hx,?_⟩
      change u*(c*x) = r*x
      rw [he,mul_comm c u,mul_assoc]
    | zero => exact ⟨0,zero_mem _,mul_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,hx,rfl⟩ := ha
      obtain ⟨y,hy,rfl⟩ := hb
      exact ⟨x+y,add_mem hx hy,mul_add _ _ _⟩
    | smul a b _ hb =>
      obtain ⟨x,hx,rfl⟩ := hb
      exact ⟨a*x,I.mul_mem_left a hx,mul_left_comm _ _ _⟩
  let f : I → I := fun z => ⟨u*z,I.mul_mem_left _ z.property⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,hx,he⟩ := hs _ z.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  intro y hy hh
  have h : f ⟨y,hy⟩ = f 0 := Subtype.ext (hh.trans (mul_zero u).symm)
  exact congrArg Subtype.val ((Finite.injective_iff_surjective.mpr hf) h)

end
end ModuleSAT.FiniteRing

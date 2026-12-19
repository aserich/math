module
public import ModuleSAT.DualGraph

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {I : Type} [Finite I] {N : ℕ} [NeZero N]
  {K : AddSubgroup G} {J H L : AddSubgroup F} {α : G →+ F}

omit [Finite G] in
def shear (A : G →+ G) : G × G ≃+ G × G where
  toFun x := (x.1,x.2+A x.1)
  invFun x := (x.1,x.2-A x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk];congr 1;abel

omit [Finite G] [Finite F] in
theorem swap_images {f g : G →+ F} {A B : F →+ F}
    (ha : ∀ x, A (f x) = g x) (hb : ∀ x, B (g x) = f x) :
    ∃ T : F × F ≃+ F × F, ∀ x, T (f x,0) = (g x,0) := by
  refine ⟨((shear A).trans AddEquiv.prodComm).trans (shear B).symm,fun x => ?_⟩
  change (0+A (f x),f x-B (0+A (f x))) = _
  rw [zero_add,ha,hb,sub_self]

omit [Finite G] in
theorem extend_component (hN : ∀ y : F, N • y = 0)
    {f : G →+ F} {g : G →+ ZMod N} (h : f.ker ≤ g.ker) :
    ∃ A : F →+ ZMod N, ∀ x, A (f x) = g x := by
  have hh : f.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    apply h
    exact AddMonoidHom.mem_ker.mpr (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx))
  let h₀ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g,hh⟩
  obtain ⟨A,ha⟩ := extend_dual hN h₀
  exact ⟨A,fun x => (ha (f.rangeRestrict x)).trans
    (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x)⟩

omit [Finite G] in
theorem extend_all {f g : G →+ (I → ZMod N)} (h : f.ker ≤ g.ker) :
    ∃ A : (I → ZMod N) →+ (I → ZMod N), ∀ x, A (f x) = g x := by
  have hh (i : I) : f.ker ≤ ((Pi.evalAddMonoidHom (fun _ => ZMod N) i).comp g).ker := by
    intro x hx
    exact AddMonoidHom.mem_ker.mpr (congrFun (AddMonoidHom.mem_ker.mp (h hx)) i)
  choose A ha using fun i => extend_component
    (fun y : I → ZMod N => funext fun j => zmod_period (y j)) (hh i)
  exact ⟨AddMonoidHom.pi A,fun x => funext fun i => ha i x⟩

omit [Finite G] in
/-- Two encodings with the same kernel become equivalent on doubling
    the target. No common direct complement is needed. -/
theorem stabilized {f g : G →+ (I → ZMod N)} (h : f.ker = g.ker) :
    ∃ T : ((I → ZMod N) × (I → ZMod N)) ≃+ ((I → ZMod N) × (I → ZMod N)),
      ∀ x, T (f x,0) = (g x,0) := by
  obtain ⟨A,ha⟩ := extend_all h.le
  obtain ⟨B,hb⟩ := extend_all h.ge
  exact swap_images ha hb

end
end ModuleSAT


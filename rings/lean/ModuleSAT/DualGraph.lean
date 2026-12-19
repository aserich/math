module
public import ModuleSAT.Dual

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F]
  {N : ℕ} [NeZero N]

theorem extend_dual (hN : ∀ x : G, N • x = 0) {I : AddSubgroup G} (ρ : I →+ ZMod N) :
    ∃ χ : G →+ ZMod N, ∀ x : I, χ x = ρ x := by
  have := sufficient hN
  let S := AddSubgroup.toSubgroup I
  let A := Multiplicative (ZMod N)
  let e : A ≃* Aˣ := toUnits
  let f : S →* A := {
    toFun x := .ofAdd (ρ ⟨x.1.toAdd,x.property⟩)
    map_one' := show ρ 0 = 0 from map_zero _
    map_mul' x y := show ρ (⟨x.1.toAdd,x.property⟩ + ⟨y.1.toAdd,y.property⟩) =
      ρ ⟨x.1.toAdd,x.property⟩ + ρ ⟨y.1.toAdd,y.property⟩ from map_add _ _ _ }
  obtain ⟨φ,hφ⟩ := MonoidHom.domRestrict_surjective A S (e.toMonoidHom.comp f)
  refine ⟨AddMonoidHom.toMultiplicative.symm (e.symm.toMonoidHom.comp φ),fun x => ?_⟩
  let y : S := ⟨.ofAdd x.val,x.property⟩
  have he : φ y.val = e (f y) := DFunLike.congr_fun hφ y
  change e.symm (φ y.val) = f y
  rw [he,e.symm_apply_apply]

def annihilator (I : AddSubgroup (G →+ ZMod N)) : AddSubgroup G := ⨅ d : I, d.val.ker

omit [NeZero N] [Finite G] in
theorem mem_ann {I : AddSubgroup (G →+ ZMod N)} {x : G} :
    x ∈ annihilator I ↔ ∀ d ∈ I, d x = 0 := by
  simp [annihilator,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]

theorem ann_mem (hN : ∀ x : G, N • x = 0) {I : AddSubgroup (G →+ ZMod N)}
    {d : G →+ ZMod N} (h : ∀ x ∈ annihilator I, d x = 0) : d ∈ I := by
  by_contra hn
  obtain ⟨χ,hχ,hd⟩ := separate character_period hn (N := N)
  obtain ⟨x,rfl⟩ := eval_surj hN χ
  exact hd (h x (mem_ann.mpr hχ))

/-- If all attainable zero imbalances have zero total evaluation, the
    attainable pairs form a graph of evaluation at a single input. -/
theorem graph_point (hN : ∀ x : G, N • x = 0)
    {S : AddSubgroup ((G →+ ZMod N) × ZMod N)}
    (h : ∀ y, ((0 : G →+ ZMod N),y) ∈ S → y = 0) :
    ∃ z : G, ∀ d y, (d,y) ∈ S → d z = y := by
  let f : S →+ (G →+ ZMod N) := (AddMonoidHom.fst _ _).comp S.subtype
  let g : S →+ ZMod N := (AddMonoidHom.snd _ _).comp S.subtype
  have hh : f.rangeRestrict.ker ≤ g.ker := by
    rintro ⟨⟨d,y⟩,hm⟩ he
    have hd : d = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp he)
    subst d
    exact h y hm
  let ψ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g,hh⟩
  obtain ⟨χ,hχ⟩ := extend_dual character_period ψ
  obtain ⟨z,rfl⟩ := eval_surj hN χ
  refine ⟨z,fun d y hy => ?_⟩
  let u : S := ⟨(d,y),hy⟩
  exact (hχ (f.rangeRestrict u)).trans
    (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u)

end
end ModuleSAT


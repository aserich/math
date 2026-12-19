module
public import ModuleSAT.Shear
public import ModuleSAT.FirstLaw

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {I : Type} [Finite I] {N : ℕ} [NeZero N]
  {K : AddSubgroup G} {J H L : AddSubgroup F} {α : G →+ F}

open scoped Classical in
def encodeBy (e : I → (G →+ ZMod N)) (K : AddSubgroup G) : G →+ (I → ZMod N) :=
  AddMonoidHom.pi fun i => if K ≤ (e i).ker then e i else 0

omit [Finite I] in
theorem encode_ker (hG : ∀ x : G, N • x = 0)
    {e : I → (G →+ ZMod N)} (he : Function.Surjective e) (K : AddSubgroup G) :
    (encodeBy e K).ker = K := by
  ext x
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro hx
    by_contra hn
    obtain ⟨χ,hχ,hh⟩ := separate hG hn
    obtain ⟨i,rfl⟩ := he χ
    have hu : K ≤ (e i).ker := fun y hy => AddMonoidHom.mem_ker.mpr (hχ y hy)
    exact hh (by simpa only [encodeBy,AddMonoidHom.pi_apply,ite_eq_left hu,
      Pi.zero_apply] using congrFun hx i)
  intro hx
  funext i
  rw [encodeBy,AddMonoidHom.pi_apply]
  split
  · rename_i h
    exact AddMonoidHom.mem_ker.mp (h hx)
  rfl

omit [Finite G] [Finite F] [Finite V] in
theorem encode_comp {f : G →+ F} {g : F →+ V} :
    (g.comp f).ker = g.ker.comap f := rfl

omit [Finite G] [Finite F] [Finite V] in
theorem cross_kernel {f g : F →+ V} (he : H ⊓ f.ker = H ⊓ g.ker) :
    (f.comp H.subtype).ker = (g.comp H.subtype).ker := by
  ext x
  exact ⟨fun h => (show (x:F) ∈ H ⊓ g.ker from he ▸ ⟨x.property,h⟩).2,
         fun h => (show (x:F) ∈ H ⊓ f.ker from he.symm ▸ ⟨x.property,h⟩).2⟩

abbrev Dbl (I : Type) (N : ℕ) := (I → ZMod N) × (I → ZMod N)

def storeIn (f : F →+ (I → ZMod N)) : F →+ Dbl I N := f.prod 0

omit [Finite F] [Finite I] [NeZero N] in
theorem storeIn_ker (f : F →+ (I → ZMod N)) : (storeIn f).ker = f.ker := by
  ext x
  simp [storeIn,AddMonoidHom.mem_ker]

omit [Finite F] [Finite G] [Finite V] in
theorem row_encoding {k : ℕ} (a : Mark G F k)
    (u : G →+ (I → ZMod N)) (v f : F →+ (I → ZMod N))
    (h : ∀ i, (f.comp (a i)).ker = u.ker) (hV : H ⊓ f.ker = H ⊓ v.ker) :
    ∃ (T : F →+ Dbl I N) (b : Mark (Dbl I N) (Dbl I N) k),
      (∀ i, Function.Bijective (b i)) ∧ (∀ i x, T (a i x) = b i (storeIn u x)) ∧
        ∀ y ∈ H, T y = storeIn v y := by
  obtain ⟨A,hA⟩ := stabilized (cross_kernel hV)
  choose B hB using fun i => stabilized (h i).symm
  refine ⟨A.toAddMonoidHom.comp (storeIn f),fun i => ((B i).trans A).toAddMonoidHom,
    fun i => ((B i).trans A).bijective,fun i x => ?_,fun y hy => ?_⟩
  · exact congrArg A (hB i x).symm
  exact hA ⟨y,hy⟩

end
end ModuleSAT


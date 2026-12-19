module
public import ModuleSAT.Delete
public import ModuleSAT.Support

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

def Dist.supp (p : Dist X) := {i | 0 < p i}

theorem Dist.supp_nonempty (p : Dist X) : p.supp.Nonempty := p.positive

theorem Dist.term (p : Dist X) {f : X → ℝ} (hf : ∀ i, 0 ≤ f i) (x : X) :
    p x * f x ≤ p.E f :=
  single_le_sum (f := fun i => p i * f i) (fun i _ => mul_nonneg (p.nn i) (hf i)) (mem_univ x)

theorem Dist.hit (p : Dist X) {f : X → ℝ} (hf : ∀ i, 0 ≤ f i)
    {x : X} (hx : 0 < p x) (h : 0 < f x) : 0 < p.E f :=
  (mul_pos hx h).trans_le (p.term hf x)

omit [Fintype X] in
theorem prod_positive {f : X → ℝ} {S : Finset X} (hf : ∀ i, 0 ≤ f i) :
    0 < ∏ i ∈ S, f i ↔ ∀ i ∈ S, 0 < f i := by
  refine ⟨fun h i hi => ?_,fun h => prod_pos h⟩
  apply lt_of_le_of_ne (hf i)
  intro he
  exact h.ne (prod_eq_zero hi he.symm).symm

theorem iid_positive {v : Config X k} : 0 < iid p k v ↔ ∀ i, 0 < p (v i) := by
  change 0 < ∏ i, p (v i) ↔ _
  rw [prod_positive (fun _ => p.nn _)]
  simp

theorem iid_mass (p : Dist X) (x : X) (k : ℕ) :
    iid p k (fun _ => x) = p x ^ k := by simp [iid]

theorem chance_pos {F : X → Prop} :
    0 < chance p F ↔ ∃ x, 0 < p x ∧ F x := by
  constructor
  · intro h
    by_contra! hh
    have hu := eq_on_pos p (f := fun x => mask (F x)) (g := fun _ => 0)
      (fun x hx => drop (hh x hx))
    rw [Dist.const] at hu
    exact h.ne' hu
  rintro ⟨x,hx,hf⟩
  exact p.hit (fun i => mask_nn (F i)) hx (by rw [keep hf];norm_num)

theorem chance_of {F : X → Prop} {x : X} (hf : F x) : p x ≤ chance p F := by
  have he := p.term (fun i => mask_nn (F i)) x
  rwa [keep hf,mul_one] at he

theorem image_pos {v : X → Y} {y : Y} :
    0 < p.image v y ↔ ∃ x, 0 < p x ∧ v x = y := by
  rw [← Dist.test,Dist.image_E]
  exact chance_pos

section
variable {G : Type} [AddCommGroup G] [Finite G] {x : Rate G} {C : AddSubgroup G}

theorem present_pos {z : AddSubgroup G → Bool} :
    0 < present x z ↔ ∀ C, z C → 0 < x C := by
  change 0 < ∏ U, touch (x U) (z U) ↔ _
  rw [prod_positive (fun i => touch_nn (x i) (z i))]
  simp only [mem_univ,forall_const]
  apply forall_congr'
  intro U
  cases z U <;> simp [touch,Real.exp_pos,sub_pos,Real.exp_lt_one_iff]

theorem single_site (hc : 0 < x C) : 0 < site x C := by
  classical
  refine image_pos.mpr ⟨fun T => decide (T=C),present_pos.mpr (by simp [hc]),?_⟩
  apply le_antisymm
  · exact (iInf_le _ C).trans (by simp)
  exact le_iInf fun T => by by_cases h : T = C <;> simp [h]

theorem least_site (x : Rate G) :
    ∃ K, 0 < site x K ∧ ∀ U, 0 < site x U → K ≤ U := by
  classical
  let z : AddSubgroup G → Bool := fun U => decide (0 < x U)
  refine ⟨pile z,image_pos.mpr ⟨z,present_pos.mpr (by simp [z]),rfl⟩,?_⟩
  intro U hu
  obtain ⟨v,hv,rfl⟩ := image_pos.mp hu
  refine iInf_mono fun T => ?_
  by_cases hh : v T
  · simp [hh,z,present_pos.mp hv T hh]
  simp [hh]
end

end
end ModuleSAT


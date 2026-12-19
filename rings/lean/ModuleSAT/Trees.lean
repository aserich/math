module
public import ModuleSAT.Support

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {D G F : Type*} [Fintype D] [AddCommGroup G] [AddCommGroup F]
    {P : Set (G →+ F)} {Q : Set F} {K : AddSubgroup G} {z : G}

/-- Any root value in z+K can be completed using values in the same coset
    in the remaining slots, for any allowed marks. -/
def Completes (D : Type*) [Fintype D] (P : Set (G →+ F)) (Q : Set F)
    (K : AddSubgroup G) (z : G) : Prop :=
  ∀ a ∈ P, ∀ b : D → G →+ F, (∀ j, b j ∈ P) →
    ∀ y ∈ Q, ∀ x ∈ K, ∃ u : D → G, (∀ j, u j ∈ K) ∧
      a (z + x) + ∑ j, b j (z + u j) = y

theorem completion_images (hc : Completes D P Q K z) (hq : Q.Nonempty)
    {a b : G →+ F} (ha : a ∈ P) (hb : b ∈ P) : K.map a ≤ K.map b := by
  obtain ⟨y,hy⟩ := hq
  intro w hw
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hw
  obtain ⟨u,hu,hu'⟩ := hc a ha (fun _ => b) (fun _ => hb) y hy x hx
  obtain ⟨v,hv,hv'⟩ := hc a ha (fun _ => b) (fun _ => hb) y hy 0 K.zero_mem
  have he : a x + ∑ j, b (u j) = ∑ j, b (v j) := by
    simp only [map_add, add_zero, Finset.sum_add_distrib] at hu' hv'
    apply add_left_cancel (a := a z + ∑ _j : D, b z)
    rw [add_add_add_comm] at hu'
    rw [← add_assoc] at hv'
    exact hu'.trans hv'.symm
  have hvK := common_sum (K := K) (a := fun _ : D => b) (J := K.map b)
    (fun _ => rfl) hv
  have huK := common_sum (K := K) (a := fun _ : D => b) (J := K.map b)
    (fun _ => rfl) hu
  rw [eq_sub_of_add_eq he]
  exact (K.map b).sub_mem hvK huK

def Responds (D : Type*) [Fintype D] (P : Set (G →+ F)) (Q : Set F)
    (K : AddSubgroup G) (z : G) (J : AddSubgroup F) : Prop :=
  (∀ a ∈ P, K.map a = J) ∧
  ∀ a ∈ P, ∀ b : D → G →+ F, (∀ j, b j ∈ P) →
    ∀ y ∈ Q, y - (a z + ∑ j, b j z) ∈ J

theorem response_exists (hc : Completes D P Q K z) (hp : P.Nonempty)
    (hq : Q.Nonempty) : ∃ J, Responds D P Q K z J := by
  obtain ⟨c,hc'⟩ := hp
  have hmap (a) (ha : a ∈ P) : K.map a = K.map c :=
    le_antisymm (completion_images hc hq ha hc') (completion_images hc hq hc' ha)
  refine ⟨K.map c, hmap, ?_⟩
  intro a ha b hb y hy
  obtain ⟨u,hu,hu'⟩ := hc _ ha b hb y hy 0 K.zero_mem
  simp only [map_add, add_zero, Finset.sum_add_distrib, ← add_assoc] at hu'
  rw [← hu', add_sub_cancel_left]
  exact common_sum (fun j => hmap (b j) (hb j)) hu

theorem response_completes [Nonempty D] {J : AddSubgroup F}
    (h : Responds D P Q K z J) : Completes D P Q K z := by
  intro a ha b hb y hy x hx
  have hin : a x ∈ J := by
    rw [← h.1 _ ha]
    exact AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨u,hu,hu'⟩ := common_send (a := b) (U := fun _ => K)
    (fun j => h.1 (b j) (hb j)) (fun _ => le_rfl) (le_refl J) _
    (J.sub_mem (h.2 _ ha b hb _ hy) hin)
  refine ⟨u,hu,?_⟩
  simp only [map_add, Finset.sum_add_distrib, hu']
  rw [add_add_add_comm, add_sub_cancel, add_sub_cancel]

end
end ModuleSAT


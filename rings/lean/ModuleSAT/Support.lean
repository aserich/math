module
public import ModuleSAT.Product

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {G F D : Type*} [AddCommGroup G] [AddCommGroup F]

/-- The common intersection K occurs, and every supported single message
    with equal other inputs and equal other maps occurs. -/
structure Supported (P : Set (G →+ F)) (M : Set (AddSubgroup G))
    (K : AddSubgroup G) : Prop where
  occurs : K ∈ M
  least : ∀ U ∈ M, K ≤ U
  message : ∀ a ∈ P, ∀ b ∈ P, (K.map b).comap a ∈ M

variable {P : Set (G →+ F)} {M : Set (AddSubgroup G)} {K : AddSubgroup G}

theorem Supported.image_le (h : Supported P M K)
    {a b} (ha : a ∈ P) (hb : b ∈ P) : K.map a ≤ K.map b := by
  rintro y hy
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
  exact h.least _ (h.message a ha b hb) hx

theorem Supported.images_equal (h : Supported P M K)
    {a b} (ha : a ∈ P) (hb : b ∈ P) : K.map a = K.map b :=
  le_antisymm (h.image_le ha hb) (h.image_le hb ha)

theorem Supported.common (h : Supported P M K) (hP : P.Nonempty) :
    ∃ J, ∀ a ∈ P, K.map a = J := by
  obtain ⟨b,hb⟩ := hP
  exact ⟨_,fun _ ha => h.images_equal ha hb⟩

variable [Fintype D]

def CanSend (a : D → G →+ F) (U : D → AddSubgroup G) (H : AddSubgroup F) : Prop :=
  ∀ y ∈ H, ∃ u : D → G, (∀ i, u i ∈ U i) ∧ ∑ i, a i (u i) = y

theorem common_sum {J : AddSubgroup F} {a : D → G →+ F}
    (ha : ∀ j, K.map (a j) = J) {u : D → G} (hu : ∀ j, u j ∈ K) :
    ∑ i, a i (u i) ∈ J := by
  apply J.sum_mem
  intro i _
  rw [← ha i]
  exact AddSubgroup.mem_map.mpr ⟨_,hu i,rfl⟩

theorem common_residual {J H : AddSubgroup F} {a : D → G →+ F}
    (ha : ∀ j, K.map (a j) = J) (hy : CanSend a (fun _ => K) H) :
    H ≤ J := by
  intro y hh
  obtain ⟨u,hu,rfl⟩ := hy _ hh
  exact common_sum ha hu

variable [Nonempty D]

theorem common_send {J H : AddSubgroup F} {a : D → G →+ F}
    {U : D → AddSubgroup G} (ha : ∀ i, K.map (a i) = J)
    (hu : ∀ i, K ≤ U i) (hH : H ≤ J) : CanSend a U H := by
  classical
  intro y hy
  obtain ⟨i⟩ := ‹Nonempty D›
  have h := hH hy
  rw [← ha i] at h
  obtain ⟨u,hm,rfl⟩ := AddSubgroup.mem_map.mp h
  refine ⟨Pi.single i u, ?_, ?_⟩
  · intro j
    apply hu
    by_cases hj : j = i
    · subst j; simpa
    · simp [Pi.single_eq_of_ne hj]
  rw [Fintype.sum_eq_single i]
  · simp
  intro j hj
  simp [Pi.single_eq_of_ne hj]

/-- The zero fresh-row failure criterion is a subgroup inclusion. -/
theorem support_test (h : Supported P M K) {J : AddSubgroup F}
    (hJ : ∀ a ∈ P, K.map a = J) {a : D → G →+ F} (ha : ∀ i, a i ∈ P)
    (H : AddSubgroup F) :
    (∀ U : D → AddSubgroup G, (∀ i, U i ∈ M) → CanSend a U H) ↔ H ≤ J := by
  constructor
  · intro htest
    exact common_residual (fun i => hJ _ (ha i)) (htest _ (fun _ => h.occurs))
  · intro hh U hu
    exact common_send (fun i => hJ _ (ha i)) (fun i => h.least _ (hu i)) hh

omit [Nonempty D] in
/-- If the common response misses H, the event of k equal minimal groups
    already forces the fresh test to fail. -/
theorem minimal_failure {J H : AddSubgroup F} (hn : ¬ H ≤ J)
    {a : D → G →+ F} (ha : ∀ j, K.map (a j) = J) :
    ¬ CanSend a (fun _ => K) H := fun hy => hn (common_residual ha hy)

end
end ModuleSAT


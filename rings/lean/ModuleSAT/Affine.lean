module
public import ModuleSAT.Support

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {V D G F R Y : Type*} [Fintype D] [AddCommGroup G] [AddCommGroup F]
    [AddCommGroup R] [AddCommGroup Y]

/-- The projection of the pinned homogeneous kernel is contained in K on S. -/
def SmallOn (B : (V → G) →+ Y) (pin : (V → G) →+ R) (K : AddSubgroup G)
    (S : Finset V) : Prop :=
  ∀ x, B x = 0 → pin x = 0 → ∀ i ∈ S, x i ∈ K

def accept (a : D → G →+ F) (b : F) (v : D → V) (x : V → G) : Prop :=
  ∑ j, a j (x (v j)) = b

theorem rejected {z : G} {a : D → G →+ F} {b : F}
    {K : AddSubgroup G} {J : AddSubgroup F}
    (ha : ∀ i, K.map (a i) = J) (hb : b - ∑ i, a i z ∉ J)
    {v : D → V} {x : V → G} (hx : ∀ i, x (v i) - z ∈ K) :
    ¬ accept a b v x := by
  intro he
  have h := common_sum ha hx
  simp only [map_sub, Finset.sum_sub_distrib] at h
  unfold accept at he
  rw [he] at h
  exact hb h

theorem same_pin {B : (V → G) →+ Y} {pin : (V → G) →+ R}
    {K : AddSubgroup G} {S : Finset V} (h : SmallOn B pin K S)
    {x y : V → G} (hb : B x = B y) (hp : pin x = pin y) (i : V) (hi : i ∈ S) :
    x i - y i ∈ K :=
  h (x - y) (by rw [map_sub, hb, sub_self]) (by rw [map_sub, hp, sub_self]) i hi

variable [Fintype G]

/-- A single fresh mark, supported on any list from the large set T, kills
    all solutions with specified pin values. No sampling law for the old RHS. -/
theorem obstruct_volume {M : Type*} {B : (V → G) →+ Y} {pin : (V → G) →+ R}
    {K : AddSubgroup G} {S : Finset V} (h : SmallOn B pin K S)
    {J : AddSubgroup F} (a : M → D → G →+ F) (b : M → F)
    (ha : ∀ m j, K.map (a m j) = J)
    (hr : ∀ z, ∃ m, b m - ∑ j, a m j z ∉ J)
    (d : Y) (p : R) :
    ∃ (T : Finset V) (m : M), S.card ≤ Fintype.card G * T.card ∧
      ∀ v : D → V, (∀ j, v j ∈ T) → ∀ x, B x = d → pin x = p → ¬ accept (a m) (b m) v x := by
  classical
  by_cases hy : ∃ y, B y = d ∧ pin y = p
  · obtain ⟨y,hb,hp⟩ := hy
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image univ
      (fun z => (S.filter fun i => y i = z).card) univ_nonempty
    have hl := Finset.sum_le_card_nsmul univ
      (fun v => (S.filter fun i => y i = v).card) _ hz
    rw [Finset.sum_card_fiberwise_eq_card_filter S univ y] at hl
    simp only [mem_univ, filter_true, card_univ, smul_eq_mul] at hl
    obtain ⟨m,hm⟩ := hr z
    refine ⟨S.filter (fun i => y i = z),m,hl,?_⟩
    intro v hv x hx px
    apply rejected (ha m) hm
    intro i
    obtain ⟨hi,hi'⟩ := mem_filter.mp (hv i)
    rw [← hi']
    exact same_pin h (hx.trans hb.symm) (px.trans hp.symm) _ hi
  · obtain ⟨m,_⟩ := hr 0
    refine ⟨S,m,?_,fun _ _ x hx px => (hy ⟨x,hx,px⟩).elim⟩
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos

theorem obstruct_class {M : Type*} {B : (V → G) →+ Y} {pin : (V → G) →+ R}
    {K : AddSubgroup G} {S : Finset V} (h : SmallOn B pin K S)
    {J : AddSubgroup F} (a : M → D → G →+ F) (b : M → F)
    (ha : ∀ m j, K.map (a m j) = J)
    (hr : ∀ z, ∃ m, b m - ∑ j, a m j z ∉ J)
    (d : Y) (p : R) (r : ℕ) (hs : Fintype.card G * r ≤ S.card) :
    ∃ (T : Finset V) (m : M), r ≤ T.card ∧
      ∀ v : D → V, (∀ j, v j ∈ T) → ∀ x, B x = d → pin x = p → ¬ accept (a m) (b m) v x := by
  obtain ⟨T,m,ht,hk⟩ := obstruct_volume h a b ha hr d p
  exact ⟨T,m,le_of_mul_le_mul_left (hs.trans ht) Fintype.card_pos,hk⟩

end
end ModuleSAT


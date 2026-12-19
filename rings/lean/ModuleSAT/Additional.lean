module
public import ModuleSAT.Affine

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {R L Ω : Type*} [Fintype R] [Fintype L] [Fintype Ω]

/-- For each pin record a list of forbidden fresh outcomes is known.
    Count the lists of fresh observations compatible with any record. -/
theorem mask_count (T : Finset (L → Ω)) (bad : R → Finset Ω) (q : ℕ)
    (hq : ∀ p, q ≤ (bad p).card) (ht : ∀ f ∈ T, ∃ p, ∀ l, f l ∉ bad p) :
    T.card ≤ Fintype.card R * (Fintype.card Ω - q) ^ Fintype.card L := by
  classical
  let A (p : R) := univ.filter fun f : L → Ω => ∀ i, f i ∉ bad p
  have hi : T ⊆ univ.biUnion A := by
    intro f hf
    obtain ⟨p,hp⟩ := ht f hf
    exact mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  have hb (p : R) : (A p).card ≤ (Fintype.card Ω - q) ^ Fintype.card L := by
    let g : A p → L → ↥(bad p)ᶜ := fun f i =>
      ⟨f.val i, mem_compl.mpr ((mem_filter.mp f.property).2 i)⟩
    have hg : Function.Injective g := by
      intro f f' he
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
    have hc := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, card_compl] at hc
    exact hc.trans (Nat.pow_le_pow_left (Nat.sub_le_sub_left (hq p) _) _)
  refine (card_le_card hi).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s := univ) (fun p _ => hb p)

variable {V D G F Y M : Type*} [Fintype V] [Fintype D] [Fintype G]
    [AddCommGroup G] [AddCommGroup F] [AddCommGroup Y] [AddCommGroup R] [Fintype M]

theorem additional_rows {B : (V → G) →+ Y} {pin : (V → G) →+ R}
    {K : AddSubgroup G} {S : Finset V} (h : SmallOn B pin K S)
    {J : AddSubgroup F} (a : M → D → G →+ F) (b : M → F)
    (ha : ∀ m j, K.map (a m j) = J)
    (hr : ∀ z, ∃ m, b m - ∑ j, a m j z ∉ J)
    (d : Y) (r : ℕ) (hs : Fintype.card G * r ≤ S.card)
    (T : Finset (L → M × (D → V)))
    (ht : ∀ f ∈ T, ∃ x, B x = d ∧ ∀ l, accept (a (f l).1) (b (f l).1) (f l).2 x) :
    T.card ≤ Fintype.card R * (Fintype.card M * (Fintype.card V ^ Fintype.card D)
      - r ^ Fintype.card D) ^ Fintype.card L := by
  classical
  have hbad : ∀ p : R, ∃ bad : Finset (M × (D → V)), r ^ Fintype.card D ≤ bad.card ∧
      ∀ x, B x = d → pin x = p → ∀ e ∈ bad, ¬ accept (a e.1) (b e.1) e.2 x := by
    intro p
    obtain ⟨S',m,hr',hkill⟩ := obstruct_class h a b ha hr d p r hs
    let g : (D → ↥S') → M × (D → V) := fun v => (m, fun j => (v j).val)
    have hinj : Function.Injective g := by
      intro v w h'
      exact funext fun j => Subtype.ext (congrFun (congrArg Prod.snd h') j)
    refine ⟨univ.image g, ?_, ?_⟩
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_coe]
      exact Nat.pow_le_pow_left hr' _
    intro x hx hp e he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    exact hkill _ (fun j => (v j).property) x hx hp
  choose bad hc hk using hbad
  have good : ∀ f ∈ T, ∃ p, ∀ l, f l ∉ bad p := by
    intro f hf
    obtain ⟨x,hx,hf'⟩ := ht f hf
    exact ⟨pin x, fun l he => hk _ x hx rfl _ he (hf' l)⟩
  simpa only [Fintype.card_prod, Fintype.card_fun] using
    mask_count T bad (r ^ Fintype.card D) hc good

end
end ModuleSAT


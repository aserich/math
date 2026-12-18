module
public import UE.Preserve

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

theorem iid_uniform {X : Type} [Fintype X] [Nonempty X] (k : ℕ) :
    iid (uniformLaw X) k = uniformLaw (Config X k) := by
  apply Dist.ext
  intro x
  change (∏ _i : Fin k, (Fintype.card X : ℝ)⁻¹) = (Fintype.card (Fin k → X) : ℝ)⁻¹
  simp

abbrev draw (V : Type) [Fintype V] [Nonempty V] (k m : ℕ) :=
  iid (iid (uniformLaw V) k) m

omit [DecidableEq V] in
theorem draw_eq [Nonempty V] (k m : ℕ) :
    draw V k m = uniformLaw (Table V m k) := by
  rw [draw,iid_uniform,iid_uniform]

variable {C : Type} [DecidableEq C]

def idMatch {I : Type} (r : I → C) : Match r r := ⟨Equiv.refl _,fun _ => rfl⟩

def orbit (r : Link m k → C) : UE.Dist (Match r r) :=
  have : Nonempty (Match r r) := ⟨idMatch r⟩
  uniformLaw _

theorem orbit_E (r : Link m k → C) (f : Match r r → ℝ) :
    (orbit r).E f = (∑ g, f g) / Fintype.card (Match r r) := by
  have : Nonempty (Match r r) := ⟨idMatch r⟩
  exact Dist.uniform_E _

theorem orbit_switch (r : Link m k → C) (f : Switch m k → ℝ) :
    (orbit r).E (fun g => f g.val) = ∑ g, mask (Respects r g) *
      f g / (Fintype.card (Match r r):ℝ) := by
  rw [orbit_E,← Finset.sum_div]
  congr 1
  have he := sum_subtype (F := (inferInstance : Fintype (Match r r))) (univ.filter (fun g : Switch m k => ∀ i, r (g i) = r i))
    (p := fun g : Switch m k => ∀ i, r (g i) = r i) (by simp) f
  rw [← he,sum_filter]
  simp [mask_def,Respects,ite_mul]

def flipGraph (p : Table V m k × Switch m k) := (shuffle p.1 p.2,p.2.symm)

omit [Fintype V] [DecidableEq V] in
theorem flip_involution : Function.Involutive (flipGraph (V := V) (m := m) (k := k)) :=
  fun _ => Prod.ext (shuffle_undo ..) rfl

omit [Fintype V] in
theorem flip_respects (d : Market k) (x : Table V m k) (g : Switch m k) :
    Respects (d.record x) g ↔ Respects (d.record (shuffle x g)) g.symm := by
  constructor
  · intro h
    rw [h.invariant]
    exact h.undo
  intro h
  have he := h.invariant
  rw [shuffle_undo] at he
  rw [he]
  exact h.undo

theorem orbit_average [Nonempty V] (d : Market k) (f : Table V m k → ℝ) :
    (draw V k m).E f = (draw V k m).E fun x =>
      (orbit (d.record x)).E fun g => f (shuffle x g.val) := by
  let L (x : Table V m k) (g) :=
    mask (Respects (d.record x) g)*f x / Fintype.card (Match (d.record x) (d.record x))
  let R (x : Table V m k) (g) :=
    mask (Respects (d.record x) g)*f (shuffle x g) /
      Fintype.card (Match (d.record x) (d.record x))
  have hl (x) : ∑ g, L x g = f x :=
    (orbit_switch (d.record x) (fun _ => f x)).symm.trans (Dist.const _ _)
  have hr (x : Table V m k) : ∑ g, R x g =
      (orbit (d.record x)).E fun g => f (shuffle x g.val) :=
    (orbit_switch (d.record x) (fun g => f (shuffle x g))).symm
  have he : ∑ p : Table V m k × Switch m k, R p.1 p.2 = ∑ p : Table V m k × Switch m k, L p.1 p.2 := by
    refine Fintype.sum_equiv (Function.Involutive.toPerm _ flip_involution) _ _ ?_
    rintro ⟨x,g⟩
    change R x g = L (shuffle x g) g.symm
    unfold R L
    rw [← flip_respects]
    by_cases h : Respects (d.record x) g
    · rw [h.invariant]
    simp [drop h]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp_rw [hl,hr] at he
  rw [draw_eq,uniformLaw,Dist.uniform_E,Dist.uniform_E,he]

end
end UE


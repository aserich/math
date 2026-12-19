module
public import ModuleSAT.Isolate

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {E D V G F : Type*} [Fintype D] [AddCommGroup G] [AddCommGroup F]

/-- Ordered slots in each row, allowing multiple uses of the same variable. -/
def system (v : E → D → V) (a : E → D → G →+ F) : (V → G) →+ (E → F) where
  toFun x e := ∑ j, a e j (x (v e j))
  map_zero' := by funext e; simp
  map_add' := by intro x y; funext e; simp [Finset.sum_add_distrib]

theorem system_apply (v : E → D → V) (a : E → D → G →+ F) (x : V → G) (e : E) :
    system v a x e = ∑ j, a e j (x (v e j)) := rfl

/-- Every slot homomorphism takes the input subgroup onto the same output subgroup. -/
def Onto (a : E → D → G →+ F) (K : AddSubgroup G) (J : AddSubgroup F) : Prop :=
  ∀ e j, K.map (a e j) = J

def Stop (v : E → D → V) (S : E → Prop) : Prop :=
  ∀ e, S e → ∀ j, ∃ f l, S f ∧ v f l = v e j ∧ (f ≠ e ∨ l ≠ j)

variable [Fintype E] [DecidableEq E]

theorem bad_stop (v : E → D → V) (a : E → D → G →+ F)
    {K : AddSubgroup G} {J : AddSubgroup F} (ha : Onto a K J) :
    Stop v (fun e => ¬ Good (system v a).range J e) := by
  classical
  intro e he j
  by_contra none
  have hmiss (f : E) (l : D) (hb : ¬ Good (system v a).range J f)
      (hneq : f ≠ e ∨ l ≠ j) : v f l ≠ v e j :=
    fun h => none ⟨f, l, hb, h, hneq⟩
  apply he
  intro y hy
  rw [← ha e j] at hy
  obtain ⟨u,hu,hval⟩ := AddSubgroup.mem_map.mp hy
  let x : V → G := Pi.single (v e j) u
  have hx (i : V) : x i ∈ K := by
    by_cases eq : i = v e j
    · subst i
      simpa [x]
    simp [x, Pi.single_eq_of_ne eq]
  have hvanish (f : E) (l : D) (hb : ¬ Good (system v a).range J f)
      (hneq : f ≠ e ∨ l ≠ j) : a f l (x (v f l)) = 0 := by
    simp [x, Pi.single_eq_of_ne (hmiss f l hb hneq)]
  have hit : system v a x e = y := by
    rw [system_apply, Fintype.sum_eq_single j (fun l h => hvanish e l he (.inr h))]
    simpa [x]
  rw [← hit]
  apply isolate (J := J) e _ (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)
  · intro f
    apply J.sum_mem
    intro l _
    rw [← ha f l]
    exact AddSubgroup.mem_map.mpr ⟨_, hx _, rfl⟩
  · intro f hne hb
    exact Finset.sum_eq_zero fun l _ => hvanish f l hb (.inl hne)

def FewStops (v : E → D → V) (r : ℕ) : Prop :=
  ∀ S : Finset E, S.Nonempty → Stop v (· ∈ S) → r ≤ S.card

def misses (I : AddSubgroup (E → F)) (J : AddSubgroup F) : Finset E :=
  by classical exact univ.filter fun e => ¬ Good I J e

@[simp] theorem mem_misses {I : AddSubgroup (E → F)} {J : AddSubgroup F} {e : E} :
    e ∈ misses I J ↔ ¬ Good I J e := by
  classical
  simp [misses]

theorem misses_mono {I I' : AddSubgroup (E → F)} {J : AddSubgroup F}
    (h : I ≤ I') : misses I' J ⊆ misses I J := by
  intro e he
  simp only [mem_misses] at *
  exact fun hg => he (good_mono h hg)

/-- A small number of missing coordinate copies in any pinned image implies
    full product coverage in the original matrix. -/
theorem release_pins (v : E → D → V) (a : E → D → G →+ F)
    {K : AddSubgroup G} {J : AddSubgroup F} (ha : Onto a K J)
    {r : ℕ} (hs : FewStops v r) {I : AddSubgroup (E → F)}
    (hI : I ≤ (system v a).range) (hf : (misses I J).card < r) :
    Covers (system v a).range J := by
  apply good_cover
  intro e
  by_contra h
  have hstop : Stop v (· ∈ misses (system v a).range J) := by
    simpa only [mem_misses] using bad_stop v a ha
  exact (not_le.mpr hf) ((hs _ ⟨e, mem_misses.mpr h⟩ hstop).trans
    (card_le_card (misses_mono hI)))

end
end ModuleSAT


module
public import UE.IID
public import UE.Conditional

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}

abbrev Board (V : Type) := Finset V → ℝ
abbrev Row (V : Type) (k : ℕ) := Fin k → V
abbrev Table (V : Type) (m k : ℕ) := Fin m → Row V k

def Strong (F : Board V) : Prop :=
  ∀ S T, F S + F T ≤ F (S ∪ T) + F (S ∩ T)

def Whole (F : Board V) : Prop := ∀ S, ∃ i : ℤ, F S = i

def topSet (F : Board V) : Finset V := by
  classical
  let s := univ.filter (fun S => ∀ T, F T ≤ F S)
  have hn : s.Nonempty := by
    obtain ⟨S,hs,h⟩ := univ.exists_max_image F univ_nonempty
    exact ⟨S,mem_filter.mpr ⟨hs,fun T => h T (mem_univ _)⟩⟩
  exact Classical.choose (s.exists_max_image Finset.card hn)

def peak (F : Board V) := F (topSet F)

omit [DecidableEq V] in
theorem top_spec (F : Board V) :
    (∀ S, F S ≤ peak F) ∧ (∀ T, peak F ≤ F T → T.card ≤ (topSet F).card) := by
  classical
  let s := univ.filter (fun S => ∀ T, F T ≤ F S)
  have hn : s.Nonempty := by
    obtain ⟨S,hs,h⟩ := univ.exists_max_image F univ_nonempty
    exact ⟨S,mem_filter.mpr ⟨hs,fun T => h T (mem_univ _)⟩⟩
  obtain ⟨ha,hb⟩ := Classical.choose_spec (s.exists_max_image Finset.card hn)
  have hx : ∀ S, F S ≤ peak F := (mem_filter.mp ha).2
  exact ⟨hx,fun T ht => hb T (mem_filter.mpr ⟨mem_univ _,fun S => (hx S).trans ht⟩)⟩

omit [DecidableEq V] in
theorem to_peak (F : Board V) (S) : F S ≤ peak F := (top_spec F).1 S

variable {F G : Board V} {S T : Finset V}

omit [DecidableEq V] in
theorem peak_le (h : ∀ S, F S ≤ a) : peak F ≤ a := h _

theorem top_max (hf : Strong F) (h : peak F ≤ F S) : S ⊆ topSet F := by
  have hh : peak F ≤ F (topSet F ∪ S) := by
    have hu := hf (topSet F) S
    change peak F + F S ≤ _ at hu
    linarith only [hu,h,to_peak F (topSet F ∩ S)]
  have he := eq_of_subset_of_card_le subset_union_left ((top_spec F).2 _ hh)
  exact (subset_union_right (s₁ := topSet F) (s₂ := S)).trans (subset_of_eq he.symm)

theorem top_mono (hf : Strong F) (h : ∀ S T, S ⊆ T → F T - F S ≤ G T - G S) :
    topSet F ⊆ topSet G := by
  have ha := hf (topSet F) (topSet G)
  have hb := h (topSet G) (topSet F ∪ topSet G) subset_union_right
  have hd : F (topSet F ∩ topSet G) ≤ F (topSet F) := to_peak F _
  have he : G (topSet G) ≤ G (topSet F ∪ topSet G) := by linarith only [ha,hb,hd]
  have hi := eq_of_subset_of_card_le subset_union_right ((top_spec G).2 _ he)
  exact (subset_union_left (s₁ := topSet F) (s₂ := topSet G)).trans (subset_of_eq hi.symm)

/-- Adding a unit reward increases the maximum exactly when its support
    is contained in the largest maximizer. -/
theorem peak_step (hf : Strong F) (hi : Whole F) (e : Board V)
    (hu : ∀ S, e S = 0 ∨ e S = 1) (hm : ∀ S T, S ⊆ T → e S ≤ e T) :
    peak (F+e) = peak F + e (topSet F) := by
  refine le_antisymm ?_ (to_peak (F+e) (topSet F))
  apply peak_le
  intro S
  rw [Pi.add_apply]
  rcases (to_peak F S).eq_or_lt with he|hl
  · exact add_le_add he.le (hm _ _ (top_max hf he.ge))
  have hs : F S + 1 ≤ peak F := by
    obtain ⟨i,hi'⟩ := hi S
    obtain ⟨j,hj⟩ := hi (topSet F)
    unfold peak at hl ⊢
    rw [hi',hj] at hl ⊢
    exact_mod_cast Int.add_one_le_of_lt (Int.cast_lt.mp hl)
  have hh : e S ≤ 1 := (hu S).elim (fun h => h.trans_le zero_le_one) Eq.le
  have hp : 0 ≤ e (topSet F) := (hu _).elim Eq.ge (fun h => zero_le_one.trans_eq h.symm)
  linarith only [hs,hh,hp]

end
end UE


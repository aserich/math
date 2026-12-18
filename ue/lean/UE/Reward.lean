module
public import UE.Hall

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}

def inside (x : Row V k) (S : Finset V) : ℝ := if ∀ i, x i ∈ S then 1 else 0
def token (x : V) (S : Finset V) : ℝ := if x ∈ S then 1 else 0

def Legal (F : Board V) := Strong F ∧ Whole F

structure UnitGain (r : Board V) : Prop where
  bin : ∀ S, r S = 0 ∨ r S = 1
  meet : ∀ S T, r (S ∩ T) = min (r S) (r T)

omit [Fintype V] in
theorem UnitGain.mono (h : UnitGain F) (hs : S ⊆ T) : F S ≤ F T := by
  have he := h.meet S T
  rw [inter_eq_left.mpr hs] at he
  exact he.trans_le (min_le_right ..)

omit [Fintype V] in
theorem UnitGain.bounds (h : UnitGain F) (S) : F S ∈ Set.Icc (0:ℝ) 1 := by
  rcases h.bin S with he|he <;> simp [he]

omit [Fintype V] in
theorem UnitGain.legal (h : UnitGain F) : Legal F := by
  refine ⟨fun S T => ?_,fun S => ?_⟩
  · rw [h.meet]
    rcases le_total (F S) (F T) with hl|hl
    · rw [min_eq_left hl,add_comm]
      exact add_le_add (h.mono subset_union_right) le_rfl
    · rw [min_eq_right hl]
      exact add_le_add (h.mono subset_union_left) le_rfl
  · rcases h.bin S with he|he
    · exact ⟨0,by simp [he]⟩
    · exact ⟨1,by simp [he]⟩

omit [Fintype V] in
theorem Legal.add (hf : Legal F) (hg : Legal G) : Legal (F+G) := by
  constructor
  · intro S T
    simp only [Pi.add_apply]
    linarith only [hf.1 S T,hg.1 S T]
  intro S
  obtain ⟨x,hx⟩ := hf.2 S
  obtain ⟨y,hy⟩ := hg.2 S
  exact ⟨x+y,by simp [hx,hy]⟩

omit [Fintype V] in
theorem inside_gain (x : Row V k) : UnitGain (inside x) := by
  refine ⟨fun S => ?_,fun S T => ?_⟩
  · unfold inside; split <;> simp
  simp only [inside,mem_inter,forall_and]
  by_cases hs : ∀ i, x i ∈ S <;> by_cases ht : ∀ i, x i ∈ T <;> simp [hs,ht]

omit [Fintype V] in
theorem token_gain (x : V) : UnitGain (token x) := by
  refine ⟨fun S => ?_,fun S T => ?_⟩
  · unfold token; split <;> simp
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [token,hs,ht]

theorem Legal.mono (hf : Legal F) (hg : UnitGain G) : topSet F ⊆ topSet (F+G) := by
  apply top_mono hf.1
  intro S T h
  simp only [Pi.add_apply]
  linarith only [hg.mono h]

theorem Legal.step (hf : Legal F) (hg : UnitGain G) :
    peak (F+G) = peak F + G (topSet F) :=
  peak_step hf.1 hf.2 _ hg.bin (fun _ _ => hg.mono)

def debit (V : Type) (b : ℝ) (S : Finset V) := -b * S.card

omit [Fintype V] in
theorem legal_debit : Legal (debit V 1) := by
  refine ⟨fun S T => ?_,fun S => ⟨-(S.card:ℤ),by simp [debit]⟩⟩
  have h : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + (T.card : ℝ) := by
    exact_mod_cast card_union_add_card_inter S T
  simp only [debit]
  linarith

end
end UE


module
public import ModuleSAT.Touching

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}

def family (m l : ℕ) := powersetCard l (univ : Finset (Fin m))

@[simp] theorem family_mem : S ∈ family m l ↔ S.card = l := by simp [family]

@[simp] theorem family_count (m l : ℕ) : (family m l).card = m.choose l := by simp [family]

def absent (J : Finset (Finset (Fin m))) (B : Instance G F k n m) :=
  ∀ T ∈ J, ¬pattern B T

def apart (J : Finset (Finset (Fin m))) (S : Finset (Fin m)) :=
  J.filter (Disjoint S)

theorem overlap_bound (hj : J ⊆ family m l) (hc : S.card = l) :
    (J \ apart J S).card ≤ l * m.choose (l-1) := by
  let f : Fin m × Finset (Fin m) → Finset (Fin m) := fun j => insert j.1 j.2
  have hh : J \ apart J S ⊆ (S ×ˢ family m (l-1)).image f := by
    intro T ht
    obtain ⟨h,h'⟩ := mem_sdiff.mp ht
    obtain ⟨r,hr,hT⟩ := not_disjoint_iff.mp
      (show ¬Disjoint S T from fun he => h' (mem_filter.mpr ⟨h,he⟩))
    refine mem_image.mpr ⟨(r,T.erase r),mem_product.mpr ⟨hr,family_mem.mpr ?_⟩,
      insert_erase hT⟩
    rw [card_erase_of_mem hT,family_mem.mp (hj h)]
  exact ((card_le_card hh).trans card_image_le).trans_eq (by rw [card_product,hc,family_count])

omit [Fintype F] [Fintype G] in
theorem apart_local (hi : r ∈ S) (B : Instance G F k n m) (x : Equation G F k n) :
    absent (apart J S) (Function.update B r x) ↔ absent (apart J S) B := by
  refine forall_congr' fun T => forall_congr' fun ht => not_congr (pattern_local ?_)
  intro s hs
  exact Function.update_of_ne (show s ≠ r from fun h =>
    disjoint_left.mp (mem_filter.mp ht).2 hi (h ▸ hs)) _ _

variable [NeZero n]

def voidProb (w : Marks G F k) (q : Dist F) (n : ℕ) [NeZero n]
    (J : Finset (Finset (Fin m))) := chance (systemLaw w q n m) (absent J)

def lost (w : Marks G F k) (q : Dist F) (n : ℕ) [NeZero n]
    (J : Finset (Finset (Fin m))) (S : Finset (Fin m)) :=
  chance (systemLaw w q n m) fun B => pattern B S ∧ absent J B

theorem void_step (w : Marks G F k) (q : Dist F) (J : Finset (Finset (Fin m)))
    (S : Finset (Fin m)) :
    voidProb w q n (insert S J) = voidProb w q n J - lost w q n J S := by
  rw [voidProb,voidProb,lost,chance,chance,chance,← Dist.sub]
  apply Dist.eq
  intro B
  have he : absent (insert S J) B ↔ ¬pattern B S ∧ absent J B :=
    forall_mem_insert S J (fun T => ¬pattern B T)
  rw [he,mask_and,mask_not,mask_and]
  ring

theorem apart_loss (w : Marks G F k) (q : Dist F) (J : Finset (Finset (Fin m)))
    (hc : S.card = l) :
    lost w q n (apart J S) S = hitRate w q n l * voidProb w q n (apart J S) :=
  pattern_away _ _ hc _ (fun _ hi => apart_local hi)

theorem void_mono (w : Marks G F k) (q : Dist F) (hj : L ⊆ J) :
    voidProb w q n J ≤ voidProb w q n L :=
  chance_mono _ fun _ h _ he => h _ (hj he)

theorem void_gap (w : Marks G F k) (q : Dist F)
    (hj : J ⊆ family m l) (hc : S.card = l) :
    voidProb w q n (apart J S) ≤ voidProb w q n J +
      ((l:ℝ) * m.choose (l-1)) * hitRate w q n l := by
  let R := J \ apart J S
  let P := systemLaw w q n m
  have h : voidProb w q n (apart J S) ≤
      chance P (fun B => absent J B ∨ ∃ T ∈ R, pattern B T) := by
    apply chance_mono
    intro B hb
    by_cases h : absent J B
    · exact Or.inl h
    unfold absent at h
    push Not at h
    obtain ⟨T,ht,hT⟩ := h
    exact Or.inr ⟨T,mem_sdiff.mpr ⟨ht,fun h => hb T h hT⟩,hT⟩
  apply (h.trans (chance_pair _ _ _)).trans
  refine add_le_add (le_refl _) ((chance_boole _ R (fun T B => pattern B T)
    (fun _ h => h)).trans ?_)
  have he (T) (ht : T ∈ R) : chance P (fun B => pattern B T) = hitRate w q n l :=
    pattern_chance w q (family_mem.mp (hj (mem_sdiff.mp ht).1))
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap_bound hj hc) (chance_nn _ _)

end
end ModuleSAT


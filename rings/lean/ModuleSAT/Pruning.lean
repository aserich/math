module
public import ModuleSAT.Grammar

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}

/-- Given the rest of the tree and the imbalance, exactly one evaluation
    at this node has to be avoided. All cheaper answers must be that one. -/
def Preferred (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ)
    (d : G →+ ZMod N) (y : ZMod N) (m : ℕ) :=
  ∃ z, y ≠ z ∧ ∀ l < m, ∀ u, produces p q k N d u l → u = z

theorem replace_sum {A : Type} [AddCommMonoid A] (v : Fin k → A) (i : Fin k) (b : A) :
    (∑ j, Function.update v i b j) + v i = (∑ j, v j) + b := by
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ v (mem_univ i),
    Function.update_self,add_right_comm]
  have he := sum_congr (s₁ := univ.erase i) (f := Function.update v i b) (g := v)
    rfl (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
  rw [he]

omit [NeZero N] in
theorem preferred_branch (ha : 0 < iid p k a) (hb : 0 < q b)
    (hu : ∀ j, TreeDP p q k N (D j) (W j) (M j) h)
    (he : ∀ j, j ≠ i → D j + χ.comp (a j) = 0)
    (hp : Preferred p q k N (D i + χ.comp (a i)) ((∑ j, W j) + χ b) ((∑ j, M j)+1))
    (j : Fin k) :
    Preferred p q k N (D j) (W j) (M j) := by
  obtain ⟨z,hz,hmin⟩ := hp
  let c := ∑ r ∈ univ.erase j, W r
  refine ⟨z - (c + χ b),?_,?_⟩
  · intro h
    apply hz
    rw [← sum_erase_add _ _ (mem_univ j),h]
    unfold c
    abel
  intro l hl u hv
  let W' := Function.update W j u
  let M' := Function.update M j l
  have hh (r) : produces p q k N (D r) (W' r) (M' r) := by
    by_cases h : r = j
    · simpa only [h,W',M',Function.update_self]
    simp only [W',M',Function.update_of_ne h]
    exact ⟨_,hu r⟩
  have hw := produces.step ha hb χ i hh he
  have hl' : (∑ r, M' r)+1 < (∑ r, M r)+1 := by
    have := replace_sum M j l
    unfold M';omega
  have hr := hmin _ hl' _ hw
  have ht := replace_sum W j u
  rw [← hr]
  unfold W' c
  rw [← sum_erase_add univ W (mem_univ j)] at ht
  have hs : (∑ x, Function.update W j u x) = (∑ r ∈ univ.erase j, W r) + u :=
    add_right_cancel (ht.trans (add_right_comm _ _ _))
  rw [hs];abel

def labelsAt (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ) [NeZero N]
    (m : ℕ) (d : G →+ ZMod N) : Finset (ZMod N) := by
  classical
  exact univ.filter (fun y => ∃ l ≤ m, produces p q k N d y l)

theorem mem_labels : y ∈ labelsAt p q k N m d ↔ ∃ l ≤ m, produces p q k N d y l := by
  classical
  simp [labelsAt]

def progress (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ) [NeZero N] (m : ℕ) :=
  ∑ d, min 2 (labelsAt p q k N m d).card

theorem progress_lt (hu : produces p q k N d y m) (hp : Preferred p q k N d y m)
    (hl : l < m) : progress p q k N l < progress p q k N m := by
  obtain ⟨z,hz,he⟩ := hp
  have hs (e) : labelsAt p q k N l e ⊆ labelsAt p q k N m e := by
    intro u hh
    obtain ⟨j,hj,h⟩ := mem_labels.mp hh
    exact mem_labels.mpr ⟨_,hj.trans hl.le,h⟩
  have hh : labelsAt p q k N l d ⊆ {z} := by
    intro u ha
    obtain ⟨j,hj,h⟩ := mem_labels.mp ha
    exact mem_singleton.mpr (he _ (hj.trans_lt hl) _ h)
  have ht := card_lt_card ((ssubset_iff_of_subset (hs d)).mpr
    ⟨y,mem_labels.mpr ⟨m,le_rfl,hu⟩,fun h => hz (mem_singleton.mp (hh h))⟩)
  have h₁ := card_le_card hh
  rw [card_singleton] at h₁
  exact sum_lt_sum (fun e _ => min_le_min le_rfl (card_le_card (hs e)))
    ⟨d,mem_univ _,by omega⟩


theorem compressed (hu : TreeDP p q k N d y m h) (hp : Preferred p q k N d y m) :
    TreeDP p q k N d y m (progress p q k N m) := by
  induction hu with
  | start => exact .start _
  | @link D W M h a b ha hb χ i hu he ih =>
    have hv := TreeDP.link ha hb χ i hu he
    have hl := preferred_branch ha hb hu he hp
    have ht (r : Fin k) := progress_lt (show produces _ _ _ _ _ _ _ from ⟨_,hv⟩) hp
      (Nat.lt_succ_of_le (single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_univ r)))
    generalize hj : progress p q k N ((∑ j, M j)+1) = j at *
    cases j with
    | zero => exact (Nat.not_lt_zero _ (ht i)).elim
    | succ j =>
      exact .link ha hb χ i (fun r => (ih r (hl r)).more (Nat.le_of_lt_succ (ht r))) he

theorem progress_bound (p : Dist (G →+ F)) (q : Dist F) (k m : ℕ)
    (hN : ∀ x : G, N • x = 0) : progress p q k N m ≤ 2 * Fintype.card G := by
  have he := sum_le_card_nsmul univ (fun d => min 2 (labelsAt p q k N m d).card) 2
    (fun _ _ => min_le_left _ _)
  rw [card_univ,← Nat.card_eq_fintype_card,dual_size hN,Nat.card_eq_fintype_card,
    smul_eq_mul,Nat.mul_comm] at he
  exact he

/-- Two distinct evaluations per imbalance suffice for a shortest witness.
    There is no height factor for the size of the output group. -/
theorem prune_height (hN : ∀ x : G, N • x = 0) (hu : produces p q k N d y m)
    (hp : Preferred p q k N d y m) :
    TreeDP p q k N d y m (2 * Fintype.card G) :=
  (compressed hu.choose_spec hp).more (progress_bound p q k m hN)

end
end ModuleSAT


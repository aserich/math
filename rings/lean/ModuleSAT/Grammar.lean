module
public import ModuleSAT.DualGraph

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

/-- Each row joins k rooted trees. The root at slot i remains free. The
    other k−1 roots have to balance exactly before they become internal.
    The indices are root imbalance, total evaluation, row cost, height budget. -/
inductive TreeDP {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
    (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ) :
    (G →+ ZMod N) → ZMod N → ℕ → ℕ → Prop where
  | start (h : ℕ) : TreeDP p q k N 0 0 0 h
  | link {D : Fin k → G →+ ZMod N} {W : Fin k → ZMod N} {M : Fin k → ℕ} {h : ℕ}
      {a : Mark G F k} {b : F} (ha : 0 < iid p k a) (hb : 0 < q b)
      (χ : F →+ ZMod N) (i : Fin k)
      (branches : ∀ j, TreeDP p q k N (D j) (W j) (M j) h)
      (balance : ∀ j, j ≠ i → D j + χ.comp (a j) = 0) :
      TreeDP p q k N (D i + χ.comp (a i)) ((∑ j, W j) + χ b) ((∑ j, M j)+1) (h+1)

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}

def produces (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ)
    (d : G →+ ZMod N) (y : ZMod N) (m : ℕ) :=
  ∃ h, TreeDP p q k N d y m h

omit [NeZero N] in
theorem TreeDP.more (hp : TreeDP p q k N d y m h) (hl : h ≤ l) : TreeDP p q k N d y m l := by
  induction hp generalizing l with
  | start => exact .start _
  | link ha hb χ i _ he ih =>
    cases l with
    | zero => omega
    | succ l => exact .link ha hb χ i (fun j => ih j (by omega)) he

omit [NeZero N] in
theorem TreeDP.cost (hp : TreeDP p q k N d y m h) : TreeDP p q k N d y m m := by
  induction hp with
  | start => exact .start _
  | link ha hb χ i _ he ih =>
    exact .link ha hb χ i (fun j => (ih j).more
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))) he

omit [NeZero N] in
theorem produces.step (ha : 0 < iid p k a) (hb : 0 < q b)
    (χ : F →+ ZMod N) (i : Fin k) (hu : ∀ j, produces p q k N (D j) (W j) (M j))
    (he : ∀ j, j ≠ i → D j + χ.comp (a j) = 0) :
    produces p q k N (D i + χ.comp (a i)) ((∑ j, W j) + χ b) ((∑ j, M j)+1) := by
  exact ⟨_,.link ha hb χ i (h := ∑ j, M j) (fun j => (hu j).choose_spec.cost.more
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))) he⟩

omit [NeZero N] in
theorem empty_tree (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ) : produces p q k N 0 0 0 :=
  ⟨0,.start _⟩

theorem update_sum {A : Type} [AddCommMonoid A] (v : Fin k → A) (i : Fin k) (b : A) :
    ∑ j, Function.update v i (v i + b) j = (∑ j, v j) + b := by
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ v (mem_univ i),
    Function.update_self,add_assoc]
  exact congrArg (· + (v i + b)) (sum_congr rfl fun j hj =>
    Function.update_of_ne (mem_erase.mp hj).1 _ _)

omit [NeZero N] in
theorem produces.join (h₁ : produces p q k N d y m) (h₂ : produces p q k N e z n) :
    produces p q k N (d+e) (y+z) (m+n) := by
  obtain ⟨l,hl⟩ := h₁
  induction hl with
  | start => simpa
  | @link D W M h a b ha hb χ i hu he ih =>
    let D' := Function.update D i (D i + e)
    let W' := Function.update W i (W i + z)
    let M' := Function.update M i (M i + n)
    have ht (j) : produces p q k N (D' j) (W' j) (M' j) := by
      by_cases hj : j = i
      · simpa only [hj,D',W',M',Function.update_self] using ih i
      simp only [D',W',M',Function.update_of_ne hj]
      exact ⟨_,hu j⟩
    have hh := produces.step ha hb χ i ht (fun j hj => by
      rw [show D' j = D j from Function.update_of_ne hj _ _]
      exact he _ hj)
    simp only [D',W',M',Function.update_self,update_sum] at hh
    rwa [add_right_comm (D i),add_right_comm (∑ j, W j),add_right_comm (∑ j, M j)] at hh

end
end ModuleSAT


module
public import ModuleSAT.Law

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

def patch (S : Finset (Fin k)) (x y : Config X k) : Config X k :=
  fun i => if i ∈ S then y i else x i

def weave (p q : Dist X) (S : Finset (Fin k)) (f : Config X k → ℝ) :=
  (iid p k).E fun x => (iid q k).E fun y => f (patch S x y)

theorem weave_nil (p q : Dist X) (f : Config X k → ℝ) :
    weave p q ∅ f = (iid p k).E f := by unfold weave patch; simp

theorem weave_full (p q : Dist X) (f : Config X k → ℝ) :
    weave p q univ f = (iid q k).E f := by unfold weave patch; simp

theorem weave_sub (p q : Dist X) (S : Finset (Fin k)) (f g : Config X k → ℝ) :
    weave p q S (fun u => f u - g u) = weave p q S f - weave p q S g := by
  simp only [weave,Dist.sub]

theorem weave_le (p q : Dist X) (S : Finset (Fin k)) {f : Config X k → ℝ}
    (h : ∀ u, f u ≤ b) : weave p q S f ≤ b := by
  unfold weave
  exact (Dist.mono _ fun _ => (Dist.mono _ fun _ => h _).trans_eq
    (Dist.const _ b)).trans_eq (Dist.const _ b)

def changeOne (p q : Dist X) (f : Config X k → ℝ) (i : Fin k) (u : Config X k) :=
  q.E (fun c => f (Function.update u i c)) - p.E (fun c => f (Function.update u i c))

theorem weave_insert (p q : Dist X) {S : Finset (Fin k)} {i : Fin k} (h : i ∉ S)
    (f : Config X k → ℝ) :
    weave p q (insert i S) f - weave p q S f = weave p q S (changeOne p q f i) := by
  unfold changeOne
  rw [weave_sub]
  congr 1
  · apply Dist.eq
    intro x
    rw [iid_refresh q i (fun y => f (patch (insert i S) x y))]
    apply Dist.eq
    intro y
    apply Dist.eq
    intro c
    apply congrArg f
    funext j
    by_cases hj : j = i <;> simp [patch,hj]
  unfold weave
  rw [iid_refresh p i (fun x => (iid q k).E fun y => f (patch S x y))]
  apply Dist.eq
  intro x
  rw [Dist.swap]
  apply Dist.eq
  intro y
  apply Dist.eq
  intro c
  apply congrArg f
  funext j
  by_cases hj : j = i <;> simp [patch,hj,h]

theorem weave_est (p q : Dist X) (f : Config X k → ℝ) (g : Fin k → ℝ)
    (h : ∀ (i : Fin k) (S : Finset (Fin k)), i ∉ S → weave p q S (changeOne p q f i) ≤ g i) :
    (iid q k).E f - (iid p k).E f ≤ ∑ i, g i := by
  suffices hh : ∀ S : Finset (Fin k), weave p q S f - (iid p k).E f ≤ ∑ i ∈ S, g i by
    simpa only [weave_full] using hh univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [weave_nil]
  | @insert i S hi ih =>
    rw [sum_insert hi]
    have he := h i S hi
    rw [← weave_insert p q hi] at he
    linarith

section
variable [Preorder X]

def Below (p q : Dist X) : Prop := ∀ f : X → ℝ, Monotone f → p.E f ≤ q.E f

theorem Below.rfl (p : Dist X) : Below p p := fun _ _ => le_rfl
theorem Below.trans (h : Below p q) {u : Dist X} (hu : Below q u) :
    Below p u := fun f hf => le_trans (h f hf) (hu f hf)
theorem Below.anti (h : Below p q) {f : X → ℝ} (hf : Antitone f) : q.E f ≤ p.E f := by
  have he := h (fun x => 0 - f x) fun _ _ hh => sub_le_sub le_rfl (hf hh)
  simpa only [Dist.sub,Dist.const,sub_le_sub_iff_left] using he

theorem Below.change (h : Below p q) {f : Config X k → ℝ} (hf : Monotone f)
    (i : Fin k) (u : Config X k) : 0 ≤ changeOne p q f i u := by
  apply sub_nonneg.mpr
  apply h
  intro x y he
  apply hf
  intro j
  by_cases hj : j = i <;> simp [hj,he]

theorem Below.weave (h : Below p q) {f : Config X k → ℝ} (hf : Monotone f)
    (S : Finset (Fin k)) : (iid p k).E f ≤ ModuleSAT.weave p q S f := by
  induction S using Finset.induction_on with
  | empty => exact (weave_nil _ _ _).ge
  | @insert i S hi ih =>
    apply le_trans ih
    rw [← sub_nonneg,weave_insert p q hi]
    exact Dist.nonneg _ fun _ => Dist.nonneg _ fun _ => h.change hf _ _

theorem Below.product (h : Below p q) (k : ℕ) : Below (iid p k) (iid q k) := by
  intro f hf
  simpa only [weave_full] using h.weave hf univ

theorem Below.reverse (h : Below q p) {f : Config X k → ℝ} (hf : Monotone f)
    (S : Finset (Fin k)) : ModuleSAT.weave p q S f ≤ (iid p k).E f := by
  induction S using Finset.induction_on with
  | empty => exact (weave_nil _ _ _).le
  | @insert i S hi ih =>
    apply le_trans _ ih
    rw [← sub_nonneg,← neg_sub,weave_insert p q hi,neg_nonneg]
    exact weave_le _ _ _ fun u => sub_nonpos.mpr (sub_nonneg.mp (h.change hf i u))

end

end
end ModuleSAT


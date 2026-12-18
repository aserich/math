module
public import UE.SmallCost

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}

abbrev Sample (V M : Type) (m k : ℕ) := Table V m k × Config M m

def game (W : Rules A M k) (V : Type) [Fintype V] [Nonempty V] (m : ℕ) :
    UE.Dist (Sample V M m k) := (draw V k m).prod (iid W.law m)

def solves (W : Rules A M k) (X : Sample V M m k) (z : V → A) :=
  ∀ e, W.test (X.2 e) (z ∘ X.1 e)

def internal (S : Finset V) (u : Row V k) := ∀ i, u i ∈ S

def within (W : Rules A M k) (S : Finset V) (X : Sample V M m k) (z : V → A) :=
  ∀ e, internal S (X.1 e) → W.test (X.2 e) (z ∘ X.1 e)

def closeTo (W : Rules A M k) (t : ℝ) (S : Finset V) (z : V → A) :=
  ∃ a, W.common a ∧ (S.card:ℝ) ≤ (group z a S).card + t * Fintype.card V

def rigid (W : Rules A M k) (p t : ℝ) (X : Sample V M m k) :=
  ∃ S : Finset V, p * Fintype.card V ≤ (S.card:ℝ) ∧
   ∀ z, solves W X z → closeTo W t S z

def join (X : Sample V M m k) (Y : Sample V M l k) : Sample V M (m+l) k :=
  (Fin.append X.1 Y.1, Fin.append X.2 Y.2)

omit [Fintype A] [DecidableEq A] [Nonempty A] [Fintype V] [Nonempty V] [DecidableEq V] in
theorem solve_join (X : Sample V M m k) (Y : Sample V M l k) (z : V → A) :
    solves W (join X Y) z → within W S X z ∧ within W S Y z := by
  intro h
  simp only [solves,join,Fin.forall_fin_add,Fin.append_left,Fin.append_right] at h
  exact ⟨fun i _ => h.1 i, fun j _ => h.2 j⟩

theorem iid_append {D : Type} [Fintype D] (P : UE.Dist D) (m l)
    (f : Config D (m+l) → ℝ) :
    (iid P (m+l)).E f = (iid P m).E fun x => (iid P l).E fun y => f (Fin.append x y) := by
  change (∑ x, (∏ i, P (x i))*f x) = _
  rw [← (Fin.appendEquiv m l).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right,mul_assoc]
  simp only [Dist.E,Finset.mul_sum]
  rfl

omit [Fintype A] [DecidableEq A] [Nonempty A] [DecidableEq V] in
theorem game_append (W : Rules A M k) (m l) (f : Sample V M (m+l) k → ℝ) :
    (game W V (m+l)).E f =
      (game W V m).E fun X => (game W V l).E fun Y => f (join X Y) := by
  simp only [game,draw,Dist.prod_E,join]
  rw [iid_append]
  apply Dist.eq
  intro x
  rw [Dist.swap (iid W.law m) (iid (iid (uniformLaw V) k) l)]
  exact Dist.eq _ fun y => iid_append W.law m l (fun s => f (Fin.append x y,s))

omit [Fintype A] [DecidableEq A] [Nonempty A] [Fintype V] [Nonempty V] in
theorem inside_mask (S : Finset V) (u : Row V k) :
    inside u S = mask (internal S u) := by
  simp [mask_def,inside,internal]

omit [Fintype A] [DecidableEq A] [Nonempty A] [Fintype V] [Nonempty V] [DecidableEq V] in
theorem within_eq {z w : V → A} (h : ∀ i ∈ S, z i = w i) (X : Sample V M m k) :
    within W S X z → within W S X w := by
  intro h' e he
  rw [show w ∘ X.1 e = z ∘ X.1 e from funext fun i => (h _ (he i)).symm]
  exact h' e he

omit [Fintype A] [Nonempty A] [DecidableEq V] [Nonempty V] in
theorem close_eq {z w : V → A} (h : ∀ i ∈ S, z i = w i) :
    closeTo W t S z → closeTo W t S w := by
  rintro ⟨a,ha,hs⟩
  have he : group w a S = group z a S :=
    filter_congr (fun i hi => by rw [h _ hi])
  exact ⟨a,ha,he.symm ▸ hs⟩

end
end UE


module
public import ModuleSAT.Obstruction

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

theorem iid_append (p : Dist X) (m l : ℕ) (f : Config X (m+l) → ℝ) :
    (iid p (m+l)).E f = (iid p m).E fun x => (iid p l).E fun y => f (Fin.append x y) := by
  change (∑ z, (∏ i, p (z i)) * f z) = ∑ x, (∏ i, p (x i)) *
    (∑ y, (∏ i, p (y i)) * f (Fin.append x y))
  rw [← (Fin.appendEquiv m l).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Finset.mul_sum,mul_assoc];rfl

theorem iid_zip (p : Dist X) (q : Dist Y) (m : ℕ) (f : Config X m → Config Y m → ℝ) :
    (iid (p.prod q) m).E (fun z => f (Prod.fst ∘ z) (Prod.snd ∘ z)) =
    (iid p m).E (fun x => (iid q m).E (f x)) := by
  let e : (Config X m × Config Y m) ≃ Config (X × Y) m :=
    ⟨fun z i => (z.1 i,z.2 i),fun v => (Prod.fst ∘ v,Prod.snd ∘ v),fun _ => rfl,fun _ => rfl⟩
  change (∑ z, (∏ i, p (z i).1 * q (z i).2) * f (Prod.fst ∘ z) (Prod.snd ∘ z)) =
    ∑ x, (∏ i, p (x i)) * ∑ y, (∏ i, q (y i)) * f x y
  rw [← e.sum_comp,Fintype.sum_prod_type]
  simp only [e,Equiv.coe_fn_mk,Finset.prod_mul_distrib,Finset.mul_sum,mul_assoc];rfl

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

abbrev Equation (G F : Type) [AddCommGroup G] [AddCommGroup F] (k n : ℕ) := Row G F k n × F
abbrev Instance (G F : Type) [AddCommGroup G] [AddCommGroup F] (k n m : ℕ) :=
  Config (Equation G F k n) m

def targets (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) (z : G) :=
  AddSubgroup.closure {y | ∃ (a : Mark G F k) (b : F), 0 < iid p k a ∧ 0 < q b ∧
    y = b - ∑ j, a j z}

theorem targets_le {z : G} :
    targets p q k z ≤ H ↔ ∀ (a : Mark G F k), 0 < iid p k a → ∀ b, 0 < q b →
      b - ∑ j, a j z ∈ H := by
  rw [targets,AddSubgroup.closure_le]
  exact ⟨fun h a ha b hb => h ⟨a,b,ha,hb,rfl⟩,by rintro h _ ⟨a,b,ha,hb,rfl⟩;exact h a ha b hb⟩

def satisfies (x : Config G n) (r : Equation G F k n) := lin r.1 x = r.2
def sat (B : Instance G F k n m) := ∃ x, ∀ e, satisfies x (B e)

omit [Fintype G] [Fintype F] in
theorem sat_iff {B : Instance G F k n m} :
    sat B ↔ ∃ x, mat (Prod.fst ∘ B) x = Prod.snd ∘ B := by
  simp only [sat,satisfies,funext_iff,mat_apply,Function.comp_apply]

def rhsSuccess (q : Dist F) (Z : Batch G F k n m) :=
  chance (iid q m) (fun b => ∃ x, mat Z x = b)

variable [NeZero n]

def equations (w : Marks G F k) (q : Dist F) (n : ℕ) [NeZero n] :=
  (rowLaw w n).prod q

def success (w : Marks G F k) (q : Dist F) (n : ℕ) [NeZero n] (m : ℕ) :=
  chance (iid (equations w q n) m) sat

theorem success_eq (w : Marks G F k) (q : Dist F) (m : ℕ) :
    success w q n m = (draws w n m).E (rhsSuccess q) := by
  simp only [success,chance,sat_iff,equations]
  exact iid_zip _ _ _ (fun Z b => mask (∃ x, mat Z x = b))

end
end ModuleSAT


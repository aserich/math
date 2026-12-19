module
public import ModuleSAT.Spread
public import ModuleSAT.Trees

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

abbrev Kernel (G : Type) [AddCommGroup G] (n : ℕ) := AddSubgroup (Config G n)
abbrev Ensemble (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) := Law (Config G n)
abbrev Row (G F : Type) [AddCommGroup G] [AddCommGroup F] (k n : ℕ) :=
  Mark G F k × (Fin k → Fin n)

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

def coord (p : Fin n) : Config G n →+ G := Pi.evalAddMonoidHom (fun _ => G) p

def proj (L : Kernel G n) (p : Fin n) := L.map (coord p)

def lin (r : Row G F k n) : Config G n →+ F where
  toFun x := ∑ i, r.1 i (x (r.2 i))
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

def mat (R : Config (Row G F k n) m) : Config G n →+ Config F m :=
  system (fun e => (R e).2) fun e => (R e).1

omit [Finite G] [Finite F] in
theorem mat_apply (R : Config (Row G F k n) m) (x : Config G n) (e : Fin m) :
    mat R x e = lin (R e) x := rfl

omit [Finite G] in
theorem proj_mono (h : L ≤ M) (p : Fin n) : proj L p ≤ proj M p :=
  AddSubgroup.map_mono h

omit [Finite G] in
theorem proj_mem (p : Fin n) {x : Config G n} (hx : x ∈ L) :
    x p ∈ proj L p := AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩

omit [Finite G] [Finite F] in
theorem lin_le (L : Kernel G n) (r : Row G F k n) :
    L.map (lin r) ≤ reach r.1 (proj L ∘ r.2) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
  change (∑ i, r.1 i (x (r.2 i))) ∈ _
  apply AddSubgroup.sum_mem
  exact fun i _ =>
    (le_iSup (fun j => (proj L (r.2 j)).map (r.1 j)) i)
      (AddSubgroup.mem_map.mpr ⟨_,proj_mem _ hx,rfl⟩)

theorem lin_cost (L : Kernel G n) (r : Row G F k n) :
    cost L (lin r).ker ≤ log (Nat.card F) := by
  rw [← image_cost,← hsize_top]
  exact hsize_mono le_top

theorem coord_cost (L : Kernel G n) (C : AddSubgroup G) (p : Fin n) :
    cost L (C.comap (coord p)) = cost (proj L p) C := by
  rw [← slice_cost, sup_cost]
  rfl

theorem group_nn (G : Type) [Finite G] [AddCommGroup G] : 0 ≤ log (Nat.card G) := by
  rw [← hsize_top]
  exact hsize_nonneg _

theorem config_log (G : Type) [Finite G] [AddCommGroup G] (n : ℕ) :
    log (Nat.card (Config G n)) = n * log (Nat.card G) := by
  rw [Config,Nat.card_fun,Nat.card_fin,Nat.cast_pow,log_pow]

theorem config_le (L : Kernel G n) : hsize L ≤ n * log (Nat.card G) :=
  (hsize_mono (le_top (a := L))).trans_eq (hsize_top.trans (config_log _ _))

variable [NeZero n]

def uni (n : ℕ) [NeZero n] := Dist.uniform (Fin n)

def rowLaw (w : Marks G F k) (n : ℕ) [NeZero n] : Dist (Row G F k n) :=
  w.prod (iid (uni n) k)

def rowCut (w : Marks G F k) (n : ℕ) [NeZero n] : Ensemble G n :=
  (rowLaw w n).image fun r => (lin r).ker

def unary (n : ℕ) [NeZero n] (C : AddSubgroup G) : Ensemble G n :=
  (uni n).image fun p => C.comap (coord p)

def empirical (L : Kernel G n) : Law G := (uni n).image (proj L)

theorem empirical_order (h : L ≤ M) : Below (empirical L) (empirical M) := by
  intro f hf
  rw [empirical,empirical,Dist.image_E,Dist.image_E]
  exact Dist.mono _ fun p => hf (proj_mono h p)

theorem unary_drop (C : AddSubgroup G) (L : Kernel G n) :
    (unary n C).E (cost L) = bill (empirical L) C := by
  rw [unary,Dist.image_E,bill,empirical,Dist.image_E]
  exact Dist.eq _ fun p => coord_cost L C p

theorem row_drop (w : Marks G F k) (L : Kernel G n) :
    (rowCut w n).E (cost L) =
      (rowLaw w n).E fun r => hsize (L.map (lin r)) := by
  rw [rowCut,Dist.image_E]
  exact Dist.eq _ fun _ => (image_cost L _).symm

theorem row_gain (w : Marks G F k) (L : Kernel G n) :
    ((rowLaw w n).E fun r => hsize (reach r.1 (proj L ∘ r.2))) = gain w (empirical L) := by
  rw [rowLaw,Dist.prod_E,gain]
  exact w.eq fun a => iid_map _ (proj L) k (fun U => hsize (reach a U))

theorem row_upper (w : Marks G F k) (L : Kernel G n) :
    (rowCut w n).E (cost L) ≤ gain w (empirical L) := by
  rw [row_drop,← row_gain]
  exact Dist.mono _ fun r => hsize_mono (lin_le L r)

theorem unary_spread (C : AddSubgroup G) :
    Spread (unary n C) (log (Nat.card G) ^ 2) :=
  Spread.cut _ _ fun U p => (coord_cost U C p).trans_le (cost_le _ _)

theorem row_spread (w : Marks G F k) :
    Spread (rowCut w n) (log (Nat.card F) ^ 2) :=
  Spread.cut _ _ lin_cost

end
end ModuleSAT


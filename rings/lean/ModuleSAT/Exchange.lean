module
public import ModuleSAT.Resample

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

def pull (e : Equiv.Perm (Fin n)) : Config G n →+ Config G n where
  toFun x := x ∘ e
  map_zero' := rfl
  map_add' _ _ := rfl

def rename (e : Equiv.Perm (Fin n)) (L : Kernel G n) : Kernel G n := L.comap (pull e)

omit [Finite G] in
theorem rename_proj (e : Equiv.Perm (Fin n)) (L : Kernel G n) (p : Fin n) :
    proj (rename e L) (e p) = proj L p := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
    exact AddSubgroup.mem_map.mpr ⟨pull e x,hx,rfl⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
  refine AddSubgroup.mem_map.mpr ⟨x ∘ e.symm,?_,by simp [coord]⟩
  change (x ∘ e.symm) ∘ e ∈ L
  simpa [Function.comp_assoc] using hx

def SymmLaw (P : Ensemble G n) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) (f : Rate (Config G n)), P.E (f ∘ rename e) = P.E f

theorem SymmLaw.join (h : SymmLaw P) (h' : SymmLaw Q) : SymmLaw (P ⊠ₘ Q) := by
  intro e f
  rw [join_E,join_E]
  have he (L : Kernel G n) :
      Q.E (fun M => (f ∘ rename e) (L ⊓ M)) = Q.E (fun M => f (rename e L ⊓ M)) := by
    refine Eq.trans ?_ (h' e (fun M => f (rename e L ⊓ M)))
    exact Q.eq fun M => congrArg f (AddSubgroup.comap_inf _ _ _)
  simp only [he]
  exact h e (fun L => Q.E fun M => f (L ⊓ M))

theorem SymmLaw.replicate (h : SymmLaw P) (m : ℕ) : SymmLaw (copies P m) := by
  induction m with
  | zero =>
    intro e f
    simp [rename]
  | succ m ih => exact ih.join h

variable [NeZero n]

theorem uni_perm (e : Equiv.Perm (Fin n)) (f : Fin n → ℝ) :
    (uni n).E (fun p => f (e p)) = (uni n).E f := Dist.uniform_comp e f

theorem rename_empirical (e : Equiv.Perm (Fin n)) (L : Kernel G n) :
    empirical (rename e L) = empirical L := by
  apply Dist.ext_E
  intro f
  rw [empirical,empirical,Dist.image_E,Dist.image_E,← uni_perm e]
  simp only [rename_proj]

theorem symm_pin : SymmLaw (unary n (⊥ : AddSubgroup G)) := by
  intro e f
  rw [unary,Dist.image_E,Dist.image_E]
  exact uni_perm e (fun p => f (unaryCut G p))

theorem symm_rows (w : Marks G F k) : SymmLaw (rowCut w n) := by
  intro e f
  have he : (uni n).image e = uni n :=
    Dist.ext_E fun g => (Dist.image_E _ _ _).trans (uni_perm _ _)
  rw [rowCut,Dist.image_E,Dist.image_E,rowLaw,Dist.prod_E,Dist.prod_E]
  apply w.eq
  intro a
  have hh := iid_map (uni n) e k (fun v => f (lin (a,v)).ker)
  rw [he] at hh
  exact hh

theorem yard_symm (w : Marks G F k) (m d : ℕ) : SymmLaw (yard w n m d) := by
  intro e f
  unfold yard smooth sweep
  rw [Dist.mix_E,Dist.mix_E]
  exact Dist.eq _ fun i =>
    (((symm_rows w).replicate m).join (symm_pin.replicate i)) e f

theorem exchange (h : SymmLaw P) (p : Fin n) (f : Law G → ℝ) (g : Rate G) :
    (P.E fun L => f (empirical L) * g (proj L p)) =
      P.E (fun L => f (empirical L) * (empirical L).E g) := by
  have he (i : Fin n) :
      (P.E fun L => f (empirical L) * g (proj L i)) =
      P.E (fun L => f (empirical L) * g (proj L p)) := by
    let e := Equiv.swap p i
    have hh : e p = i := Equiv.swap_apply_left _ _
    rw [← h e]
    apply P.eq
    intro L
    simp only [Function.comp_apply,rename_empirical,← hh,rename_proj]
  simp only [empirical,Dist.image_E,← Dist.left]
  rw [Dist.swap]
  change _ = (uni n).E (fun i => P.E fun L => f (empirical L) * g (proj L i))
  simp only [he,Dist.const]
  rfl

end
end ModuleSAT


module
public import ModuleSAT.Principal

@[expose] public section
namespace ModuleSAT.TwoForm
open Real Finset Filter Topology
noncomputable section

variable {F G : Type} [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
  {p : Dist (G →+ F)} {μ : Law G} {k : ℕ} {t u : ℝ}

/-- The output is one prime-field symbol. -/
def scalar (F : Type) [AddCommGroup F] := ∀ U : AddSubgroup F, U = ⊥ ∨ U = ⊤

def blank (v : (G →+ F) × AddSubgroup G) := v.2.map v.1 = ⊥

def z (p : Dist (G →+ F)) (μ : Law G) := chance (p.prod μ) blank

theorem z_mem (p : Dist (G →+ F)) (μ : Law G) : z p μ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨chance_nn _ _,chance_le _ _⟩

omit [Fintype F] [Fintype G] in
theorem reach_zero (a : Mark G F k) (U : Config (AddSubgroup G) k) :
    reach a U = ⊥ ↔ ∀ i, blank (a i,U i) := by
  simp only [blank,← le_bot_iff,reach,iSup_le_iff]

omit [Fintype F] [Fintype G] in
theorem omit_zero (a : Mark G F k) (U : Config (AddSubgroup G) k) (i : Fin k) :
    omitAt a U i = ⊥ ↔ ∀ j ∈ univ.erase i, blank (a j,U j) := by
  rw [omitAt,reach_zero]
  constructor
  · intro h j hj
    simpa only [Function.update_of_ne (mem_erase.mp hj).1] using h j
  intro h j
  by_cases hj : j = i
  · simp [hj,blank]
  rw [Function.update_of_ne hj]
  exact h j (mem_erase.mpr ⟨hj,mem_univ _⟩)

theorem scalar.misses (h : scalar F) (p : Dist (G →+ F)) (μ : Law G) (k : ℕ) :
    missing (iid p k) μ = log (Nat.card F) * z p μ ^ k := by
  rw [missing_eq,← iid_zip,z,← iid_every,chance,← Dist.left]
  apply Dist.eq
  intro x
  rw [show (∀ i, blank (x i)) ↔ reach (Prod.fst ∘ x) (Prod.snd ∘ x) = ⊥ from
    (reach_zero _ _).symm]
  by_cases he : reach (Prod.fst ∘ x) (Prod.snd ∘ x) = ⊥
  · rw [keep he,he,hsize_bot,sub_zero,mul_one]
  rw [drop he,(h _).resolve_left he,hsize_top,sub_self,mul_zero]

omit [Fintype F] [Fintype G] in
theorem scalar.slot (h : scalar F) (a : Mark G F k) (U : Config (AddSubgroup G) k)
    (i : Fin k) (f : Rate G) (hf : f ⊤ = 0) :
    f (msg a U i) = mask (∀ j ∈ univ.erase i, blank (a j,U j)) * f (a i).ker := by
  rw [← omit_zero,msg]
  by_cases he : omitAt a U i = ⊥
  · rw [keep he,one_mul,he]; rfl
  rw [drop he,(h _).resolve_left he,AddSubgroup.comap_top,hf,zero_mul]

theorem slot_weight {X : Type} [Fintype X] (q : Dist X) (F : X → Prop)
    (g : X → ℝ) (i : Fin k) :
    (iid q k).E (fun v => mask (∀ j ∈ univ.erase i, F (v j)) * g (v i)) =
      chance q F ^ (k-1) * q.E g := by
  have he (v : Config X k) (a : X) :
      (∀ j ∈ univ.erase i, F (Function.update v i a j)) ↔ ∀ j ∈ univ.erase i, F (v j) :=
    forall_congr' fun j => forall_congr' fun hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [iid_refresh q i]
  simp only [he,Function.update_self,Dist.left,Dist.right]
  have hh := iid_subset q F (univ.erase i)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
  exact congrArg (· * q.E g) hh

theorem scalar.arrivals (h : scalar F) (p : Dist (G →+ F)) (μ : Law G) (k : ℕ)
    (f : Rate G) (hf : f ⊤ = 0) :
    charge (inbox (iid p k) μ) f = xorRate k (z p μ) * p.E (fun a => f a.ker) := by
  rw [inbox_charge,← iid_zip,Dist.sum]
  trans ∑ _i : Fin k, z p μ ^ (k-1) * p.E (fun a => f a.ker)
  swap
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,xorRate,mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  have he := slot_weight (p.prod μ) blank (fun a => f a.1.ker) i
  rw [Dist.prod_E p μ (fun a => f a.1.ker)] at he
  simp only [Dist.const] at he
  refine Eq.trans ?_ he
  exact Dist.eq _ fun v => h.slot (Prod.fst ∘ v) (Prod.snd ∘ v) i f hf

end
end ModuleSAT.TwoForm

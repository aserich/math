module
public import ModuleSAT.Select

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

/-- Law of the intersection of independent random subgroups. -/
def joinLaw (μ ν : Law G) := (μ.prod ν).image fun z => z.1 ⊓ z.2
infixl:69 " ⊠ₘ " => joinLaw

theorem join_E (μ ν : Law G) (f : Rate G) :
    (μ ⊠ₘ ν).E f = μ.E fun U => ν.E fun V => f (U ⊓ V) := by
  rw [joinLaw,Dist.image_E,Dist.prod_E]

theorem join_comm (μ ν : Law G) : μ ⊠ₘ ν = ν ⊠ₘ μ := by
  apply Dist.ext_E
  intro f
  rw [join_E,join_E,Dist.swap]
  exact ν.eq fun _ => μ.eq fun _ => by rw [inf_comm]

theorem join_assoc (μ ν ξ : Law G) : μ ⊠ₘ ν ⊠ₘ ξ = μ ⊠ₘ (ν ⊠ₘ ξ) := by
  apply Dist.ext_E
  intro f
  simp only [join_E,inf_assoc]

theorem join_move (μ ν ξ : Law G) : μ ⊠ₘ ν ⊠ₘ ξ = μ ⊠ₘ ξ ⊠ₘ ν := by
  rw [join_assoc,join_comm ν,← join_assoc]

@[simp] theorem join_top (μ : Law G) : μ ⊠ₘ point ⊤ = μ := by
  apply Dist.ext_E
  simp [join_E]

@[simp] theorem top_join (μ : Law G) : point ⊤ ⊠ₘ μ = μ := by rw [join_comm,join_top]

theorem join_below (μ ν : Law G) : Below (μ ⊠ₘ ν) μ := by
  intro f hf
  rw [join_E]
  exact μ.mono fun U => (ν.mono fun _ => hf inf_le_left).trans_eq (ν.const (f U))

theorem join_order (μ : Law G) (h : Below ν ξ) : Below (μ ⊠ₘ ν) (μ ⊠ₘ ξ) := by
  intro f hf
  rw [join_E,join_E]
  exact μ.mono fun _ => h _ fun _ _ he => hf (inf_le_inf le_rfl he)

theorem join_cost (μ ν : Law G) :
    μ.E hsize - (μ ⊠ₘ ν).E hsize = μ.E (fun U => ν.E (cost U)) := by
  unfold cost
  simp [join_E,Dist.sub]

theorem join_cost_bound (μ ν : Law G) (h : ∀ U, ν.E (cost U) ≤ b) :
    μ.E hsize - (μ ⊠ₘ ν).E hsize ≤ b := by
  rw [join_cost]
  exact (μ.mono h).trans_eq (μ.const _)

def copies (μ : Law G) : ℕ → Law G
  | 0 => point ⊤
  | m+1 => copies μ m ⊠ₘ μ

@[simp] theorem copies_zero (μ : Law G) : copies μ 0 = point ⊤ := rfl
theorem copies_succ (μ : Law G) (m : ℕ) : copies μ (m+1) = copies μ m ⊠ₘ μ := rfl

theorem copies_add (μ : Law G) (m n : ℕ) :
    copies μ (m+n) = copies μ m ⊠ₘ copies μ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc,copies_succ,ih,copies_succ,join_assoc]

theorem copies_order (μ : Law G) (h : n ≤ m) : Below (copies μ m) (copies μ n) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [copies_add]
  exact join_below _ _

theorem copies_mono (h : Below μ ν) (m : ℕ) : Below (copies μ m) (copies ν m) := by
  induction m with
  | zero => exact Below.rfl _
  | succ m ih =>
    rw [copies_succ,copies_succ]
    refine (join_order _ h).trans ?_
    rw [join_comm,join_comm (copies ν m)]
    exact join_order _ ih

theorem copies_cost (μ ν : Law G) (h : ∀ U, ν.E (cost U) ≤ b) (m : ℕ) :
    μ.E hsize - (μ ⊠ₘ copies ν m).E hsize ≤ m * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [copies_succ,← join_assoc,Nat.cast_succ]
    linarith [join_cost_bound (μ ⊠ₘ copies ν m) ν h]

theorem join_above (μ ν : Law G) (S : AddSubgroup G) :
    (μ ⊠ₘ ν).E (above S) = μ.E (above S) * ν.E (above S) := by
  have he (V : AddSubgroup G) : 1 - hit S V = above S V := by simp [above,hit,mask_not]
  simp only [join_E,above_meet,he,Dist.left,Dist.right]

theorem copies_above (μ : Law G) (m : ℕ) (S : AddSubgroup G) :
    (copies μ m).E (above S) = (μ.E (above S)) ^ m := by
  induction m with
  | zero => simp [above,mask]
  | succ m ih => rw [copies_succ,join_above,ih,pow_succ]

end
end ModuleSAT


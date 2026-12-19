module
public import ModuleSAT.Replace

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

variable [NeZero n]
  {f g : Law G → ℝ}

def signal (S : AddSubgroup G) (f : Law G → ℝ) (K : Kernel G (n+1)) :=
  f (seen K) * above S (root K)

def stick (a : ℝ) := a * (scaleTV+1)

theorem stick_nn (ha : 0 ≤ a) : 0 ≤ stick a :=
  mul_nonneg ha (add_nonneg scaleTV_pos.le zero_le_one)

theorem signal_bound (hf : Tame f a) (S : AddSubgroup G) (K : Kernel G (n+1)) :
    |signal S f K| ≤ a := by
  rw [signal,abs_mul,above,abs_of_nonneg (mask_nn _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (mask_le _)).trans (hf.size _)

omit [Finite F] in
theorem signal_shift (hf : Tame f a) (S : AddSubgroup G) (K : Kernel G (n+1))
    (r : Row G F k n) (z : Config Bool k) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (he : Perfect K r.2 → above S (root (nextK K r z)) = v) :
    |signal S f (nextK K r z) - f (seen K) * v| ≤ stick a * debt K r.2 := by
  let L := nextK K r z
  have hh : |above S (root L) - v| ≤ mask (¬ Perfect K r.2) := by
    by_cases h : Perfect K r.2
    · rw [he h,sub_self,abs_zero,drop (not_not.mpr h)]
    rw [keep h,abs_le]
    unfold above
    constructor <;> linarith [hv.1,hv.2,mask_le (S ≤ root L),mask_nn (S ≤ root L)]
  have he' := hf.close (near_next K r z)
  rw [signal,show f (seen L) * above S (root L) - f (seen K) * v =
    (f (seen L) - f (seen K)) * above S (root L) + f (seen K) * (above S (root L) - v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,above,abs_of_nonneg (mask_nn _)]
  have he'' := mul_le_of_le_one_right (abs_nonneg (f (seen L) - f (seen K))) (mask_le (S ≤ root L))
  have hm := mul_le_mul (hf.size (seen K)) hh (abs_nonneg _) hf.nn
  unfold above at *
  unfold stick debt at *
  linarith [mul_nonneg hf.nn (drift_nn K r.2)]

omit [Finite F] in
theorem signal_blank (hf : Tame f a) (S : AddSubgroup G) (K : Kernel G (n+1))
    (r : Row G F k n) :
    |signal S f (nextK K r (blank k)) - signal S f K| ≤ stick a * debt K r.2 :=
  signal_shift hf S K r _ _ ⟨mask_nn _,mask_le _⟩ (fun h => by rw [root_blank h])

omit [Finite F] in
theorem signal_tick (hf : Tame f a) (S : AddSubgroup G) (K : Kernel G (n+1))
    (r : Row G F k n) (i : Fin k) :
    |signal S f (nextK K r (tick i)) - signal S f (nextK K r (blank k)) +
      signal S f K * hit S (msg r.1 (proj (down K) ∘ r.2) i)| ≤ 2 * stick a * debt K r.2 := by
  let T := msg r.1 (proj (down K) ∘ r.2) i
  have he := signal_shift hf S K r (tick i) (above S (root K ⊓ T))
    ⟨mask_nn _,mask_le _⟩ (fun h => by rw [root_tick h])
  rw [above_meet] at he
  have hh := signal_blank hf S K r
  rw [show signal S f K = f (seen K) * above S (root K) from rfl] at hh ⊢
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hh).1,(abs_le.mp hh).2]

omit [Finite F] in
theorem signal_linear (hf : Tame f a) (S : AddSubgroup G) (K : Kernel G (n+1))
    (r : Row G F k n) :
    |linearPart (fun z => signal S f (nextK K r z)) -
      (-(signal S f K * failures r.1 S (proj (down K) ∘ r.2)))| ≤
      (k * (2 * stick a)) * debt K r.2 := by
  rw [linearPart,failures,sub_neg_eq_add,Finset.mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he := sum_le_sum (s := univ) (fun i _ => signal_tick hf S K r i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using he

omit [Finite F] in
theorem signal_osc (hf : Tame f a) (S : AddSubgroup G) (K : Kernel G (n+1))
    (r : Row G F k n) : Osc (fun z => signal S f (nextK K r z)) (2*a) :=
  fun _ _ => (abs_sub _ _).trans ((add_le_add (signal_bound hf _ _) (signal_bound hf _ _)).trans_eq
    (two_mul _).symm)

end
end ModuleSAT


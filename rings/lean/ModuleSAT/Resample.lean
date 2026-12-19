module
public import ModuleSAT.Traverse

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

theorem replace_copies (μ ν : Law G) (f : Rate G)
    (h : ∀ U, |μ.E (fun L => f (U ⊓ L)) - ν.E (fun L => f (U ⊓ L))| ≤ a)
    (d : ℕ) (ξ : Law G) :
    |(ξ ⊠ₘ copies μ d).E f - (ξ ⊠ₘ copies ν d).E f| ≤ d * a := by
  induction d generalizing ξ with
  | zero => simp
  | succ d ih =>
    let P := ξ ⊠ₘ copies μ d
    have hh : |(P ⊠ₘ μ).E f - (P ⊠ₘ ν).E f| ≤ a := by
      rw [join_E P μ,join_E P ν,← Dist.sub]
      exact Dist.abs_bound _ h
    have he := ih (ξ ⊠ₘ ν)
    rw [join_move,join_move ξ ν (copies ν d)] at he
    rw [copies_succ,copies_succ,← join_assoc,← join_assoc,Nat.cast_succ,add_mul,one_mul,
      add_comm (_*_)]
    exact (abs_sub_le _ ((P ⊠ₘ ν).E f) _).trans (add_le_add hh he)

def unaryCut (G : Type) [AddCommGroup G] (i : Fin n) : Kernel G n :=
  (⊥ : AddSubgroup G).comap (coord i)

omit [Finite G] [NeZero n] in
theorem unary_succ (G : Type) [AddCommGroup G] (p : Fin n) :
    unaryCut G p.succ = widen (unaryCut G p) := by
  ext
  simp [unaryCut,widen,AddSubgroup.mem_comap,coord]

theorem old_new_pin (test : Rate (Config G (n+1))) (hb : 0 ≤ b)
    (h : ∀ K (i j : Fin (n+1)),
      |test (K ⊓ unaryCut G i) - test (K ⊓ unaryCut G j)| ≤ b)
    (A : Ensemble G (n+1)) (d : ℕ) :
    |(smooth A d).E test - (oldPins A d).E test| ≤ d * (qn n * b) := by
  have he (K : Kernel G (n+1)) :
      |(unary (n+1) ⊥).E (fun L => test (K ⊓ L)) -
        (wide (unary n ⊥)).E (fun L => test (K ⊓ L))| ≤ qn n * b := by
    rw [unary,wide_E,unary,Dist.image_E,Dist.image_E,uniform_next,← Dist.sub]
    apply Dist.abs_bound
    intro p
    change |(coin n).E (fun u => test (K ⊓ unaryCut G (reroll p u))) -
      test (K ⊓ widen (unaryCut G p))| ≤ _
    rw [coin_E,← unary_succ]
    simp only [reroll,↓reduceIte,Bool.false_eq_true,add_sub_cancel_left,abs_mul,abs_of_pos (qn_pos _)]
    exact mul_le_mul_of_nonneg_left (h _ _ _) (qn_pos n).le
  rw [smooth,sweep,Dist.mix_E,oldPins_E,← Dist.sub]
  apply Dist.abs_bound
  intro i
  rw [pinned,pins,pins,wide_copies]
  have hp := mul_nonneg (qn_pos n).le hb
  exact (replace_copies _ _ _ he i A).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hp)

theorem hybrid_rank (w : Marks G F k) (m d : ℕ) :
    |(yard w (n+1) m d).E hsize - (hybrid w n d m 0).E hsize| ≤
      d * (qn n * log (Nat.card G)) := by
  rw [hybrid_end,yard]
  apply old_new_pin _ (group_nn G)
  intro K i j
  have hh (i : Fin (n+1)) : 0 ≤ cost K (unaryCut G i) ∧ cost K (unaryCut G i) ≤ log (Nat.card G) :=
    ⟨cost_nonneg _ _, (coord_cost K ⊥ i).trans_le (cost_le _ _)⟩
  have h1 := hh i
  have h2 := hh j
  unfold cost at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem hybrid_signal (w : Marks G F k) (m d : ℕ) (hf : Tame f a)
    (S : AddSubgroup G) :
    |(yard w (n+1) m d).E (fun K => f (empirical K) * above S (root K)) -
      (hybrid w n d m 0).E (signal S f)| ≤ a * (2/(n+1:ℝ)) + d * (qn n * (2*a)) := by
  rw [hybrid_end,yard]
  apply le_trans (abs_sub_le _ ((smooth (copies (rowCut w (n+1)) m) d).E (signal S f)) _)
  apply add_le_add
  · rw [← Dist.sub]
    apply Dist.abs_bound
    intro K
    rw [signal,← sub_mul,abs_mul,above,abs_of_nonneg (mask_nn _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mask_le _)).trans (hf.close (seen_close K))
  apply old_new_pin _ (mul_nonneg (by norm_num) hf.nn)
  intro K i j
  exact (abs_sub _ _).trans ((add_le_add (signal_bound hf _ _) (signal_bound hf _ _)).trans_eq
    (two_mul _).symm)

end
end ModuleSAT


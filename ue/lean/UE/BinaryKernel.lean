module
public import UE.Backbone
public import UE.LevelSet
public import UE.Threshold

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Parity
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


abbrev Bit := Fin 2

def checks (k : ℕ) : Rules Bit Unit k where
  law := uniformLaw _
  test := fun _ u => ∑ j, u j = 0
  ue := by
    intro _ i u
    let a := ∑ j ∈ univ \ {i}, u j
    refine ⟨-a,?_,?_⟩
    · dsimp only
      rw [sum_update_of_mem (mem_univ i)]
      exact neg_add_cancel a
    intro b hb
    dsimp only at hb
    rw [sum_update_of_mem (mem_univ i)] at hb
    exact eq_neg_of_add_eq_zero_left hb

def value (e : Row V k) (v : V → Bit) := ∑ j, v (e j)
def kernel (x : Table V m k) (v : V → Bit) := ∀ i, value (x i) v = 0

def count (x : Table V m k) : ℝ := ∑ v, mask (kernel x v)
def cost (x : Table V m k) : ℝ :=
  (m:ℝ) - Fintype.card V + log (count x)/log 2

omit [Fintype V] [DecidableEq V] in
theorem value_sub (e : Row V k) (v w : V → Bit) :
    value e (v-w) = value e v - value e w := by simp [value,sum_sub_distrib]

omit [Fintype V] [DecidableEq V] in
theorem value_add (e : Row V k) (v w : V → Bit) :
    value e (v+w) = value e v + value e w := by simp [value,sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
theorem cons_iff (e : Row V k) (x : Table V m k) (v : V → Bit) :
    kernel (Fin.cons e x : Table V (m+1) k) v ↔ kernel x v ∧ value e v = 0 := by
  simp [kernel,Fin.forall_fin_succ,and_comm]

theorem count_ge_one (x : Table V m k) : 1 ≤ count x := by
  have ht : kernel x 0 := fun _ => by simp [value]
  exact (keep ht).symm.le.trans (single_le_sum (f := fun z => mask (kernel x z))
    (fun _ _ => mask_nn _) (mem_univ _))

theorem count_pos (x : Table V m k) : 0 < count x := zero_lt_one.trans_le (count_ge_one x)

theorem count_card (x : Table V m k) :
    count x = Fintype.card {v // kernel x v} := mask_count _

omit [Fintype V] in
theorem internal_card (x : Table V m k) (S : Finset V) :
    (Fintype.card {i // ¬internal S (x i)}:ℝ) = m - ∑ i, inside (x i) S := by
  let t (i : Fin m) := internal S (x i)
  have he : Fintype.card {i // t i} ≤ m :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m)
  simp_rw [inside_mask]
  rw [mask_count,Fintype.card_subtype_compl,Fintype.card_fin,Nat.cast_sub he]

/-- Retain the bits on S and the residuals of the crossing and external
rows. Any two words with this data differ by a solution. -/
theorem information_bound (x : Table V m k) (S : Finset V) :
    (2:ℝ)^(Fintype.card V) ≤
    2^S.card * 2^Fintype.card {i // ¬internal S (x i)} * count x := by
  classical
  let D := (↥S → Bit) × ({i // ¬internal S (x i)} → Bit)
  let code (v : V → Bit) : D := (fun j => v j,fun i => value (x i.val) v)
  have hi {v w} (h : code v = code w) : kernel x (v-w) := by
    intro i
    rw [value_sub,sub_eq_zero]
    by_cases h' : internal S (x i)
    · apply sum_congr rfl
      exact fun j _ => congrFun (congrArg Prod.fst h) ⟨_,h' j⟩
    exact congrFun (congrArg Prod.snd h) ⟨i,h'⟩
  let word (d : D) : V → Bit := Function.invFun code d
  have hw (v) : code (word (code v)) = code v := Function.invFun_eq ⟨v,rfl⟩
  let enc (v : V → Bit) : D × {v // kernel x v} :=
    (code v,⟨v-word (code v),hi (hw v).symm⟩)
  have inj : Function.Injective enc := by
    intro v w h
    have hc : code v = code w := congrArg Prod.fst h
    have he : v - word (code v) = w - word (code w) :=
      congrArg (fun t => t.2.val) h
    rw [hc] at he
    exact sub_left_inj.mp he
  have ht := Fintype.card_le_of_injective enc inj
  simp only [D,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Bit,Fintype.card_fin] at ht
  rw [count_card]
  exact_mod_cast ht

theorem cost_lower (x : Table V m k) : hall 1 x ≤ cost x := by
  apply peak_le
  intro S
  have ht := log_le_log (by positivity) (information_bound x S)
  rw [log_mul (by positivity) (count_pos x).ne',log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,internal_card] at ht
  rw [grant_apply,debit,cost,← sub_le_iff_le_add',le_div_iff₀ (log_pos (by norm_num))]
  linarith only [ht]

end Parity
end
end UE

module

public import MultiView.Tree
public import MultiView.Prices

@[expose] public section

/-!
Specialize the evidence graph to triples of rows, labeled by the hidden
object in each view. Relabeling is for the analysis. The LP uses only the
three observed pair-score tables.
-/

namespace MultiView.Three
open Finset
noncomputable section

abbrev Triple (I : Type*) := I × I × I
abbrev Item (I : Type*) := Fin 3 × I × I

structure Tables (I : Type*) where
  ab : I → I → ℝ
  ac : I → I → ℝ
  bc : I → I → ℝ

variable {I : Type*} [DecidableEq I]

def others (e : Triple I) : Finset I := ({e.2.1, e.2.2} : Finset I).erase e.1

def pairs (e : Triple I) : Finset (Item I) :=
  {(0, e.1, e.2.1), (1, e.1, e.2.2), (2, e.2.1, e.2.2)}

def ends (p : Item I) : Finset I := {p.2.1, p.2.2}

private theorem covers3 (i j k : I) :
    insert i (others (i,j,k)) = ({i,j,k} : Finset I) := by
  ext x
  by_cases h : x = i <;> simp [others, h]

def arena (I : Type*) [DecidableEq I] : Arena I (Triple I) (Item I) where
  anchor := Prod.fst
  others := others
  items := pairs
  ends := ends
  fan := 2
  width := by
    rintro ⟨i,j,k⟩
    exact le_trans (card_le_card (erase_subset _ _))
      (le_trans (card_insert_le _ _) (by simp))
  inhabitedEnds := fun p => ⟨p.2.1, by simp [ends]⟩
  covers := by
    rintro ⟨i,j,k⟩ p hp
    rw [covers3]
    simp only [pairs, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [ends]

variable (W : Tables I) (c : I → ℝ)

/-- Value of an individual cross-object observation. -/
def falseWeight (p : Item I) : ℝ :=
  if p.2.1 = p.2.2 then 0 else
  match p.1.val with
  | 0 => W.ab p.2.1 p.2.2
  | 1 => W.ac p.2.1 p.2.2
  | _ => W.bc p.2.1 p.2.2

def weight (e : Triple I) : ℝ :=
  W.ab e.1 e.2.1 + W.ac e.1 e.2.2 + W.bc e.2.1 e.2.2

def localStep [Fintype I] (h : Triple I → ℝ) (e : Triple I) : ℝ :=
  (∑ p ∈ pairs e, falseWeight W p) +
    ∑ i ∈ others e, ((arena I).offer h e i - c i)

omit [DecidableEq I] in
def diagonal (i : I) : Triple I := (i,i,i)

variable [Fintype I]

def H (t : ℕ) (e : Triple I) : ℝ :=
  (arena I).value (falseWeight W) c t e

theorem H_succ (t : ℕ) (e : Triple I) :
    H W c (t+1) e = localStep W c (H W c t) e := by
  rw [H, Arena.value]
  rfl

omit [Fintype I] in
theorem false_sum (i j k : I) :
    (∑ p ∈ pairs (i,j,k), falseWeight W p) =
    (if i = j then 0 else W.ab i j) + (if i = k then 0 else W.ac i k) +
    (if j = k then 0 else W.bc j k) := by
  simp [pairs, falseWeight, add_assoc]

theorem H_diag (t : ℕ) (i : I) : H W c t (i,i,i) = 0 := by
  cases t with
  | zero => rw [H, Arena.value]
  | succ t => rw [H_succ, localStep, false_sum]; simp [others]

theorem H_upper {M : ℕ} (hw : ∀ p, 0 ≤ falseWeight W p)
    (hb : LocalBudget ends (falseWeight W) c M)
    (t : ℕ) (ht : 3^t ≤ M) (e : Triple I) :
    H W c t e ≤ c e.1 :=
  (arena I).value_le _ _ hw hb t ht e


/-- Best incoming anchor values when row 2, row 3, or both are from
different objects. The last two may still reuse a single row at the link. -/
def alone (h : Triple I → ℝ) (i : I) : ℝ :=
  best h (fun f => f.1 = i ∧ f.2.1 ≠ i ∧ f.2.2 ≠ i)

def offB (h : Triple I → ℝ) (i : I) : ℝ :=
  best h (fun f => f.1 = i ∧ f.2.1 ≠ i)

def offC (h : Triple I → ℝ) (i : I) : ℝ :=
  best h (fun f => f.1 = i ∧ f.2.2 ≠ i)

omit [DecidableEq I] in
theorem row_prices (h : Triple I → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ e, h e ≤ c e.1)
    (loss : ∀ i, Losses (W.ab i i) (W.ac i i) (W.bc i i) (c i) δ) (i : I) :
    ∃ x y z, Prices (W.ab i i) (W.ac i i) (W.bc i i) (c i) δ
      (alone h i) (offC h i) (offB h i) x y z := by
  apply prices_exist (loss i) hd (best_nonneg _ _)
  unfold offB
  rcases best_cases h (fun f => f.1 = i ∧ f.2.1 ≠ i) with he | ⟨e, ⟨he, _⟩, hv⟩
  · rw [he]; exact hc i
  · rw [← hv, ← he]; exact hh e

theorem offerB (h : Triple I → ℝ) (i j k : I) (hne : i ≠ j) :
    max (alone h j) (offB h j) ≤ (arena I).offer h (i,j,k) j := by
  have ha : alone h j ≤ offB h j :=
    best_mono h (fun _ hf => ⟨hf.1, hf.2.1⟩)
  rw [max_eq_right ha]
  apply best_mono
  rintro ⟨a,b,d⟩ ⟨he, hb⟩
  change a = j at he
  change b ≠ j at hb
  subst a
  refine ⟨rfl, ?_⟩
  intro p hp _
  change p ∈ pairs (i,j,k) at hp
  simp only [pairs, mem_insert, mem_singleton] at hp
  change p ∉ pairs (j,b,d)
  rcases hp with rfl | rfl | rfl <;> simp [pairs, hne, Ne.symm hb]

theorem offerC (h : Triple I → ℝ) (i j k : I) (hne : i ≠ k) :
    max (alone h k) (offC h k) ≤ (arena I).offer h (i,j,k) k := by
  have ha : alone h k ≤ offC h k :=
    best_mono h (fun _ hf => ⟨hf.1, hf.2.2⟩)
  rw [max_eq_right ha]
  apply best_mono
  rintro ⟨a,b,d⟩ ⟨ha, hd⟩
  change a = k at ha
  change d ≠ k at hd
  subst a
  refine ⟨rfl, ?_⟩
  intro p hp _
  change p ∈ pairs (i,j,k) at hp
  simp only [pairs, mem_insert, mem_singleton] at hp
  change p ∉ pairs (k,b,d)
  rcases hp with rfl | rfl | rfl <;> simp [pairs, hne, Ne.symm hd]


/-- The per-tuple price bound, with a discount reserved for the true diagonal.
    Its five cases are the five partitions of the three views. -/
theorem pointwise (h : Triple I → ℝ) (diag : ∀ i, h (i,i,i) = 0)
    (x y z : I → ℝ) (δ : ℝ)
    (hp : ∀ i, Prices (W.ab i i) (W.ac i i) (W.bc i i) (c i) δ
       (alone h i) (offC h i) (offB h i) (x i) (y i) (z i)) (i j k : I) :
    weight W (i,j,k) + h (i,j,k) - localStep W c h (i,j,k) ≤
    x i + y j + z k + (if i = j ∧ i = k then δ else 0) := by
  rw [localStep, false_sum]
  simp only [weight]
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simp [others, diag]
      linarith [(hp i).total]
    · have ht : h (i,i,k) ≤ offC h i := le_best h ⟨rfl, Ne.symm hik⟩
      have hs : others (i,i,k) = {k} := by
        ext u
        simp [others]
        grind
      rw [hs, sum_singleton]
      simp only [ite_true, ite_eq_right hik, true_and]
      linarith [(hp i).twelve, (hp k).three, offerC h i i k hik]
  · by_cases hik : i = k
    · subst k
      have ht : h (i,j,i) ≤ offB h i := le_best h ⟨rfl, Ne.symm hij⟩
      have hs : others (i,j,i) = {j} := by
        ext u
        simp [others]
        grind
      rw [hs, sum_singleton]
      simp only [ite_true, ite_eq_right hij, ite_eq_right (Ne.symm hij), and_true]
      linarith [(hp i).thirteen, (hp j).two, offerB h i j i hij]
    · have ht : h (i,j,k) ≤ alone h i := le_best h ⟨rfl, Ne.symm hij, Ne.symm hik⟩
      by_cases hjk : j = k
      · subst k
        have hs : others (i,j,j) = {j} := by simp [others, hij]
        rw [hs, sum_singleton]
        simp only [ite_true, ite_eq_right hij, and_self]
        linarith [(hp i).one, (hp j).twentythree, offerC h i j j hij]
      · have hs : others (i,j,k) = {j,k} := by
          ext u
          simp [others]
          grind
        rw [hs, sum_insert (by simpa using hjk), sum_singleton]
        simp [hij, hik, hjk]
        linarith [(hp i).one, (hp j).two, (hp k).three, offerB h i j k hij, offerC h i j k hik]

end
end MultiView.Three

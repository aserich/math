module
public import Selection.BitProduct

/-! Agreement up to a global permutation. No normalization by nonempty classes
is needed for the estimator constructed from the posterior. -/
@[expose] public section
open Selection Real Finset
noncomputable section
namespace Sparse.SBM
variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

def hits (a b : Q) : ℝ := if a = b then 1 else 0
def corr (a b : Q) := (Fintype.card Q : ℝ) * hits a b - 1
def pairObs (i j : Fin n) (x : Config Q n) := corr (x i) (x j)

def score (x y : Config Q n) (e : Equiv.Perm Q) :=
  (∑ i, hits (e (x i)) (y i)) / n
def agreement (x y : Config Q n) : ℝ := univ.sup' univ_nonempty (score x y)

/-- Choose a permutation uniformly among those matching the two labels at
the anchor vertex. -/
abbrev Forced (a b : Q) := {e : Equiv.Perm Q // e a = b}

instance forcedNonempty (a b : Q) : Nonempty (Forced a b) :=
  ⟨⟨Equiv.swap a b,Equiv.swap_apply_left a b⟩⟩

def chance (a b c d : Q) :=
  (Dist.uniform (Forced a b)).E fun e => hits (e.val c) d

theorem chance_eq (a b c : Q) {d e : Q} (hd : d ≠ b) (he : e ≠ b) :
    chance a b c d = chance a b c e := by
  let f : Forced a b → Forced a b := fun u =>
    ⟨u.val.trans (Equiv.swap d e),by
      simp only [Equiv.trans_apply,u.property,Equiv.swap_apply_of_ne_of_ne hd.symm he.symm]⟩
  have inv : Function.Involutive f := by
    intro u
    apply Subtype.ext
    ext x
    simp [f]
  rw [chance,chance,Dist.uniform_E,Dist.uniform_E]
  congr 1
  apply Fintype.sum_equiv inv.toPerm
  intro u
  change hits (u.val c) d = hits (Equiv.swap d e (u.val c)) e
  have h : Equiv.swap d e (u.val c) = e ↔ u.val c = d := by
    rw [← (Equiv.swap d e).injective.eq_iff (a := u.val c) (b := d)]
    simp
  simp only [hits,h]

theorem chance_off {a b c d : Q} (hc : c ≠ a) (hd : d ≠ b) :
    ((Fintype.card Q:ℝ)-1) * chance a b c d = 1 := by
  have h0 : chance a b c b = 0 := by
    have hh (u : Forced a b) : u.val c ≠ b :=
      fun h => hc (u.val.injective (h.trans u.property.symm))
    simp [chance,hits,hh]
  have h1 : (∑ e, chance a b c e) = 1 := by
    unfold chance
    rw [← Dist.sum (Dist.uniform (Forced a b)) univ (fun u e => hits (u.val c) e)]
    simp [hits]
  have he (e) : chance a b c e = chance a b c d - (if b = e then chance a b c d else 0) := by
    by_cases h : e = b
    · simp [h,h0]
    · simp [Ne.symm h, chance_eq a b c h hd]
  conv at h1 => lhs; arg 2; ext e; rw [he e]
  rw [sum_sub_distrib,Fintype.sum_ite_eq,sum_const,card_univ,nsmul_eq_mul] at h1
  linarith

/-- This pointwise identity includes the diagonal pair. -/
theorem anchored (a b c d : Q) :
    (Fintype.card Q:ℝ) * ((Fintype.card Q:ℝ)-1) * chance a b c d =
      ((Fintype.card Q:ℝ)-1) + corr a c * corr b d := by
  by_cases hc : c = a
  · subst c
    have he : chance a b a d = hits b d := by
      unfold chance
      have hu (u : Forced a b) : u.val a = b := u.property
      simp only [hu,Dist.const]
    rw [he,corr,corr,show hits a a = 1 by simp [hits]]
    ring
  have hz : hits a c = 0 := ite_eq_right (Ne.symm hc)
  rw [corr,corr,hz]
  by_cases hd : d = b
  · subst d
    have h : chance a b c b = 0 := by
      have hh (u : Forced a b) : u.val c ≠ b :=
        fun h => hc (u.val.injective (h.trans u.property.symm))
      simp [chance,hits,hh]
    rw [h,show hits b b = 1 by simp [hits]]
    ring
  rw [show hits b d = 0 from ite_eq_right (Ne.symm hd),mul_assoc, chance_off hc hd]
  ring

theorem sum_agreement (x y : Config Q n) (hn : 0 < (n : ℝ)) (hq : 1 < (Fintype.card Q : ℝ)) :
    ∑ i, ∑ j, pairObs i j x * pairObs i j y ≤
      (n:ℝ)^2 * ((Fintype.card Q:ℝ) * ((Fintype.card Q:ℝ)-1) * agreement x y -
        ((Fintype.card Q : ℝ)-1)) := by
  let q := (Fintype.card Q:ℝ)
  let A := agreement x y
  have step (i : Fin n) :
      ∑ j, pairObs i j x * pairObs i j y ≤ n * (q*(q-1)*A-(q-1)) := by
    have hh (u : Forced (x i) (y i)) : (∑ j, hits (u.val (x j)) (y j)) ≤ A*n :=
      (div_le_iff₀ hn).mp (Finset.le_sup' (score x y) (mem_univ u.val))
    have ht : (∑ j, chance (x i) (y i) (x j) (y j)) ≤ A*n := by
      unfold chance
      rw [← Dist.sum (Dist.uniform (Forced (x i) (y i))) univ
        (fun u j => hits (u.val (x j)) (y j))]
      exact (Dist.mono _ hh).trans_eq (Dist.const _ _)
    have he (j) : pairObs i j x * pairObs i j y =
        q*(q-1)*chance (x i) (y i) (x j) (y j) - (q-1) :=
      eq_sub_of_add_eq' (anchored _ _ _ _).symm
    rw [sum_congr rfl (fun j (_ : j ∈ univ) => he j),sum_sub_distrib,← mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hq' : 1 < q := hq
    have hv := mul_le_mul_of_nonneg_left ht (show 0 ≤ q*(q-1) from mul_nonneg (by linarith) (by linarith))
    linarith
  refine (sum_le_sum (s := univ) (fun i _ => step i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,← mul_assoc]


/-- Conditional on the graph, two independent posterior samples allow one to
match at an anchor, then average the other labels over the stabilizer. -/
theorem posterior_agreement (p : Selection.Dist (Config Q n)) (hn : 0 < (n : ℝ))
    (hq : 1 < (Fintype.card Q : ℝ)) :
    ∑ i, ∑ j, (p.E (pairObs i j))^2 ≤
      (n:ℝ)^2 * ((Fintype.card Q:ℝ) * ((Fintype.card Q:ℝ)-1) *
        p.E (fun y => p.E (fun x => agreement x y)) - ((Fintype.card Q : ℝ)-1)) := by
  let q := (Fintype.card Q:ℝ)
  let V := fun x y : Config Q n => ∑ i, ∑ j, pairObs i j x * pairObs i j y
  have he (y) : p.E (fun x => V x y) = ∑ i, ∑ j, p.E (pairObs i j) * pairObs i j y := by
    unfold V
    rw [p.sum univ (fun x i => ∑ j, pairObs i j x * pairObs i j y)]
    refine sum_congr rfl fun i _ => ?_
    rw [p.sum univ (fun x j => pairObs i j x * pairObs i j y)]
    exact sum_congr rfl fun j _ => p.right _ _
  have hh : p.E (fun y => p.E (fun x => V x y)) = ∑ i, ∑ j, (p.E (pairObs i j))^2 := by
    simp only [he]
    rw [p.sum univ (fun y i => ∑ j, p.E (pairObs i j) * pairObs i j y)]
    refine sum_congr rfl fun i _ => ?_
    rw [p.sum univ (fun y j => p.E (pairObs i j) * pairObs i j y)]
    exact sum_congr rfl fun j _ => by rw [p.left,sq]
  have hu (y : Config Q n) : p.E (fun x => V x y) ≤
      (n:ℝ)^2 * (q*(q-1)*p.E (fun x => agreement x y) - (q-1)) := by
    calc
      _ ≤ p.E (fun x => (n:ℝ)^2 * (q*(q-1)*agreement x y - (q-1))) :=
        p.mono fun x => sum_agreement x y hn hq
      _ = _ := by rw [p.left,p.sub,p.left,p.const]
  rw [← hh]
  refine (p.mono hu).trans_eq ?_
  rw [p.left,p.sub,p.left,p.const]

variable {Y : Type} [Fintype Y]

/-- Deterministic seed selection, separately for every observed graph. -/
theorem best_labeling [Nonempty Q] (p : Selection.Dist (Config Q n))
    (K : Config Q n → Selection.Dist Y) (hn : 0 < (n : ℝ))
    (hq : 1 < (Fintype.card Q : ℝ)) :
    ∃ T : Y → Config Q n,
      (mix p K).E (fun y => ∑ i, ∑ j, ((post p K y).E (pairObs i j))^2) ≤
        (n:ℝ)^2 * ((Fintype.card Q:ℝ) * ((Fintype.card Q:ℝ)-1) *
          p.E (fun x => (K x).E (fun y => agreement x (T y))) - ((Fintype.card Q : ℝ)-1)) := by
  have pick (y : Y) : ∃ t, ∀ z, (post p K y).E (fun x => agreement x z) ≤
      (post p K y).E (fun x => agreement x t) := by
    obtain ⟨t,_,ht⟩ := Finset.exists_max_image univ
      (fun z => (post p K y).E (fun x => agreement x z)) univ_nonempty
    exact ⟨t,fun z => ht z (mem_univ _)⟩
  choose T hT using pick
  refine ⟨T,?_⟩
  rw [← bayes p K (fun x y => agreement x (T y))]
  let q := (Fintype.card Q:ℝ)
  have he (y) : ∑ i, ∑ j, ((post p K y).E (pairObs i j))^2 ≤
      (n:ℝ)^2 * (q*(q-1)*(post p K y).E (fun x => agreement x (T y)) - (q-1)) := by
    refine (posterior_agreement (post p K y) hn hq).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine sub_le_sub ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (sub_nonneg.mpr hq.le))
    exact ((post p K y).mono (hT y)).trans_eq (Dist.const _ _)
  refine ((mix p K).mono he).trans_eq ?_
  rw [Dist.left,Dist.sub,Dist.left,Dist.const]


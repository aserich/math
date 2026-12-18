module
public import UE.WitnessCount

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Cycle
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


def edgeCost (V : Type) [Fintype V] := ((Fintype.card V:ℝ)^2)⁻¹
def tie (I : Positions n) (y : Table V (n+2) 3) :=
  headPair (y (I 1)) = headPair (y (I 0))

variable [Nonempty V]

omit [DecidableEq V] in
theorem head_chance (v : V × V) :
    chance (iid (uniformLaw V) 3) (fun u => headPair u = v) = edgeCost V := by
  obtain ⟨v,w⟩ := v
  have hh (i : V) : (uniformLaw V).E (fun j => mask (j = i)) =
      (Fintype.card V:ℝ)⁻¹ := by simp [Dist.uniform_E,uniformLaw,mask_def]
  rw [chance,iid_succ]
  have hi (a b : V) (x : Config V 1) :
      headPair (Fin.cons (α:=fun _ => V) a (Fin.cons b x)) = (a,b) := rfl
  simp only [iid_succ _ 1,hi, Prod.mk.injEq, mask_and, Dist.const, Dist.left, hh,Dist.right]
  rw [edgeCost, sq,mul_inv]

omit [DecidableEq V] in
theorem tie_event (I : Positions n) (F : Table V (n+2) 3 → Prop)
    (hf : ∀ x u, F (Function.update x (I 1) u) ↔ F x) :
    chance (draw V 3 (n+2)) (fun y => tie I y ∧ F y) =
      edgeCost V * chance (draw V 3 (n+2)) F := by
  have hd := I.injective.ne (by decide : (0:Fin 2) ≠ 1)
  rw [chance,draw,iid_refresh _ (I 1),chance,← Dist.left]
  apply Dist.eq
  intro x
  simp only [tie,hf,Function.update_self,Function.update_of_ne hd, mask_and,Dist.right]
  rw [← chance,head_chance]

omit [DecidableEq V] in
theorem tie_chance (I : Positions n) :
    chance (draw V 3 (n+2)) (tie I) = edgeCost V := by
  have h := tie_event I (fun _ : Table V (n+2) 3 => True) (by simp)
  have he : chance (draw V 3 (n+2)) (fun _ => True) = 1 := by
    simp [chance,mask,Dist.const]
  rw [he,mul_one] at h
  simpa only [and_true] using h

omit [Nonempty V] in
/-- After fixing either order of the two rows, every different overlapping
witness is impossible. -/
theorem shared {I J : Positions n} {y : Table V (n+2) 3}
    (hi : witness I y) (hj : witness J y) (a b : Fin 2) (he : I a = J b) :
    ∀ l, ∃ d, J l = I d := by
  intro l
  apply hi.2.2.2
  have e (i) := congrArg Prod.fst (hj.2.2.1 i)
  have e' := congrArg Prod.fst (hi.2.2.1 a)
  change (headPair (y (J l))).1 = (headPair (y (I 0))).1
  rw [e l, ← e b, ← he,e']

def reverse (I : Positions n) : Positions n :=
  (Equiv.swap (0:Fin 2) 1).toEmbedding.trans I

theorem pair_order {I J : Positions n} (h : ∀ l, ∃ d, J l = I d) :
    J = I ∨ J = reverse I := by
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  have h0 := J.injective.ne (show (0:Fin 2) ≠ 1 by decide)
  have hn : a ≠ b := fun he => h0 (ha.trans ((congrArg I he).trans hb.symm))
  fin_cases a <;> fin_cases b
  · exact False.elim (hn rfl)
  · left; ext i : 1; fin_cases i <;> assumption
  · right; ext i : 1; fin_cases i
    · simpa [reverse] using ha
    · simpa [reverse] using hb
  · exact False.elim (hn rfl)

theorem disjoint_cost (I J : Positions n) (hne : J ≠ I) (hnr : J ≠ reverse I) :
    chance (draw V 3 (n+2)) (fun y => witness I y ∧ witness J y) ≤ (edgeCost V)^2 := by
  by_cases hd : ∀ a b, I a ≠ J b
  · refine (chance_mono _ (G:=fun y => tie I y ∧ tie J y)
      (fun _ h => ⟨h.1.2.2.1 1,h.2.2.2.1 1⟩)).trans_eq ?_
    have ht (x : Table V (n+2) 3) (u) : tie J (Function.update x (I 1) u) ↔ tie J x := by
      simp only [tie,Function.update_of_ne (hd 1 1).symm,Function.update_of_ne (hd 1 0).symm]
    rw [tie_event _ _ ht,tie_chance,sq]
  push Not at hd
  obtain ⟨a,b,he⟩ := hd
  refine le_trans ?_ (sq_nonneg _)
  rw [chance,← Dist.const (draw V 3 (n+2)) 0]
  refine Dist.mono _ fun y => le_of_eq (drop ?_)
  exact fun h => (pair_order (shared h.1 h.2 a b he)).elim hne hnr


theorem pair_cost (I J : Positions n) :
    chance (draw V 3 (n+2)) (fun y => witness I y ∧ witness J y) ≤ (edgeCost V)^2 +
      mask (J = I)*edgeCost V + mask (J = reverse I)*edgeCost V := by
  have hp : 0 ≤ edgeCost V := by unfold edgeCost; positivity
  have h := (chance_mono (draw V 3 (n+2)) (G := tie I)
    (F := fun y => witness I y ∧ witness J y) (fun _ hw => hw.1.2.2.1 1)).trans_eq (tie_chance _)
  by_cases hj : J = I
  · rw [keep hj, one_mul]
    linarith [sq_nonneg (edgeCost V),mul_nonneg (mask_nn (J = reverse I)) hp]
  by_cases hr : J = reverse I
  · rw [keep hr, one_mul,drop hj]; nlinarith
  rw [drop hj,drop hr,zero_mul,add_zero,add_zero]
  exact disjoint_cost I J hj hr

def witnesses (x : Table V (n+2) 3) := ∑ I : Positions n, mask (witness I x)

theorem second_bound (hv : Fintype.card V = n+2) :
    (draw V 3 (n+2)).E (fun x => witnesses x ^ 2) ≤ 3 := by
  simp only [witnesses, sq, sum_mul_sum, Dist.sum,← mask_and]
  refine le_trans (sum_le_sum fun I _ => sum_le_sum fun J _ => pair_cost (V:=V) I J) ?_
  simp only [sum_add_distrib,← sum_mul,mask_def,sum_ite_eq', mem_univ, ite_true,
    sum_const,card_univ,nsmul_eq_mul,one_mul]
  have hc : (Fintype.card (Positions n):ℝ) * edgeCost V ≤ 1 := by
    rw [pair_count (Fintype.card_fin _),edgeCost,hv,Nat.cast_add,Nat.cast_ofNat]
    field_simp
    linarith
  have hp : 0 ≤ edgeCost V := by unfold edgeCost; positivity
  have hc2 := pow_le_pow_left₀ (by positivity) hc 2
  nlinarith

theorem first_bound :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n+2 → unitCost / 2 ≤ (draw V 3 (n+2)).E witnesses := by
  filter_upwards [witness_lower] with n hh
  intro V _ _ _ hv
  unfold witnesses
  rw [Dist.sum]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun I _ => hh hv I))
  simp only [sum_const,card_univ,nsmul_eq_mul,pair_count (Fintype.card_fin (n+2))]
  have hp := unitCost_pos
  field_simp
  linarith


omit [Nonempty V] in
theorem support_bound {x : Table V (n+2) 3} (h : ¬(clean x ∧ exception x)) :
    witnesses x = 0 := by
  apply sum_eq_zero
  intro I _
  exact drop fun hw => h ⟨hw.1,hw.2.1⟩

theorem lower_clean
    (hv : Fintype.card V = n+2)
    (he : unitCost / 2 ≤ (draw V 3 (n+2)).E witnesses) :
    unitCost^2 / 12 ≤ chance (draw V 3 (n+2)) (fun x => clean x ∧ exception x) := by
  let R := draw V 3 (n+2)
  let hit (x : Table V (n+2) 3) := clean x ∧ exception x
  have hh (x : Table V (n+2) 3) : 0 ≤ unitCost^2 * witnesses x ^ 2 -
      12*unitCost*witnesses x + 36*mask (hit x) := by
    by_cases h : hit x
    · rw [keep h]
      nlinarith [sq_nonneg (unitCost*witnesses x-6)]
    rw [support_bound h,drop h]; norm_num
  have hd := R.nonneg hh
  rw [Dist.add,Dist.sub,Dist.left,Dist.left,Dist.left] at hd
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 36)
  have hc := mul_le_mul_of_nonneg_left (second_bound hv) (sq_nonneg unitCost)
  have hj := mul_le_mul_of_nonneg_left he unitCost_pos.le
  change _ ≤ 36 * R.E (fun x => mask (hit x))
  unfold R at *
  linarith

theorem condition_clean (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (m : ℕ) :
    chance (draw V 3 m) (fun x => clean x ∧ exception x) ≤
      chance (iid (slots .distinct V 3) m) exception := by
  have he := favor_iid (P:=iid (uniformLaw V) 3) (f:=fun r => mask (Function.Injective r))
    (fun _ => mask_nn _) m (fun x => mask (exception x))
  simp only [chance,draw,clean,mask_and,mask_all]
  rw [← he]
  exact mul_le_of_le_one_left (Dist.nonneg _ (fun _ => mask_nn _))
    (pow_le_one₀ (chance_nn _ _) (chance_le _ _))

/-- The nonabelian example, with ordered distinct variables and exactly n rows. -/
theorem exceptions_needed :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V]
      [DecidableEq V] [Nonempty V], Fintype.card V = n →
      c ≤ chance (law groupChecks .distinct V n) (fun X => exception X.1) := by
  have hh := unitCost_pos
  refine ⟨unitCost^2/12,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 first_bound
  filter_upwards [eventually_ge_atTop (N+2)] with m hm
  intro V _ _ _ hv
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  rw [law,chance,Dist.prod_E]
  simp only [Dist.const]
  exact (lower_clean hv (hN n (by omega) hv)).trans (condition_clean V _)

end Cycle


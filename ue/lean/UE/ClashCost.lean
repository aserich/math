module
public import UE.JoinDefs

@[expose] public section
namespace UE.Repair
open Finset Function
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] [Fintype X] {i : V} {P : UE.Dist V}
  {H : V → Finset V} {k m K D : ℕ} {a b : ℝ}

/-- Union bound with a common cost for all choices of an index. -/
theorem any_cost {Q : UE.Dist X} {F : Fin k → X → Prop}
    (h : ∀ j, chance Q (F j) ≤ b) :
    chance Q (fun x => ∃ j, F j x) ≤ (k:ℝ)*b := by
  calc
    _ ≤ Q.E (fun x => ∑ j, mask (F j x)) := by
      apply Q.mono
      intro x
      by_cases hx : ∃ j, F j x
      · rw [keep hx]
        obtain ⟨j,hj⟩ := hx
        exact (keep hj).ge.trans (single_le_sum (f := fun l => mask (F l x))
          (fun _ _ => mask_nn _) (mem_univ j))
      rw [drop hx]
      exact sum_nonneg fun _ _ => mask_nn _
    _ ≤ ∑ _ : Fin k, b := by
      rw [Q.sum univ (fun x j => mask (F j x))]
      exact sum_le_sum fun j _ => h j
    _ = _ := by simp

theorem refresh_bound {Q : UE.Dist X} (j : Fin k) {F : Config X k → Prop}
    (h : ∀ z, chance Q (fun x => F (update z j x)) ≤ b) :
    chance (iid Q k) F ≤ b := by
  rw [chance,iid_refresh _ j]
  exact ((iid Q k).mono (g := fun _ => b) h).trans_eq (Dist.const _ _)

/-- Charge an event to a fresh coordinate while retaining a test on the others. -/
theorem refresh_pair {Q : UE.Dist X} (j : Fin k) {F G : Config X k → Prop}
    (hf : ∀ z x, F (update z j x) ↔ F z)
    (hg : ∀ z, chance Q (fun x => G (update z j x)) ≤ b) :
    chance (iid Q k) (fun z => F z ∧ G z) ≤ chance (iid Q k) F * b := by
  rw [chance,iid_refresh _ j,chance,← Dist.right]
  apply Dist.mono
  intro z
  simp only [hf,mask_and,Dist.left]
  exact mul_le_mul_of_nonneg_left (hg z) (mask_nn _)

theorem atom_cost (hp : ∀ v, P v ≤ a) (j : Fin k) (i : V) :
    chance (iid P k) (fun r => r j = i) ≤ a := by
  apply refresh_bound j
  intro r
  simpa [chance,Dist.E,mask_def,mul_ite] using hp i

theorem entry_cost (hp : ∀ v, P v ≤ a) (e : Fin m) (j : Fin k) (i : V) :
    chance (iid (iid P k) m) (fun z => z e j = i) ≤ a := by
  apply refresh_bound e
  intro z
  simpa only [update_self] using atom_cost hp j i

theorem set_cost (ha : 0 ≤ a) (hp : ∀ v, P v ≤ a) {S : Finset V} (hs : S.card ≤ K) :
    chance P (fun x => x ∈ S) ≤ (K:ℝ)*a := by
  calc
    _ = ∑ x ∈ S, P x := by simp [chance,Dist.E,mask_def,mul_ite]
    _ ≤ ∑ _ ∈ S, a := sum_le_sum fun x _ => hp x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha

/-- After fixing a hit, test a different coordinate against a set chosen
without using that coordinate. -/
theorem two_slots (ha : 0 ≤ a) (hp : ∀ v, P v ≤ a)
    {j l : Fin k} (hjl : j ≠ l) (i : V) (S : Row V k → Finset V)
    (hs : ∀ r, (S r).card ≤ K) (hi : ∀ r x, S (update r l x) = S r) :
    chance (iid P k) (fun r => r j = i ∧ r l ∈ S r) ≤ (K:ℝ)*a^2 := by
  refine (refresh_pair (b := (K:ℝ)*a) l (fun r x => by rw [update_of_ne hjl]) ?_).trans ?_
  · intro r
    simp only [update_self,hi]
    exact set_cost ha hp (hs r)
  calc
    _ ≤ a * (K*a) := mul_le_mul_of_nonneg_right (atom_cost hp j i) (by positivity)
    _ = _ := by ring

theorem hits_cost (hp : ∀ v, P v ≤ a) (hd : 0 < D) (i : V) :
    chance (iid (iid P k) m) (fun z => ¬ (hits i z).card ≤ D) ≤
      (m:ℝ)*k*a/D := by
  let Q := iid (iid P k) m
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  refine (markov Q (f := fun z => ((hits i z).card:ℝ)) (fun _ => by positivity)
    hd' (fun z hz => by exact_mod_cast (not_le.mp hz).le)).trans ?_
  apply div_le_div_of_nonneg_right _ hd'.le
  have he (z : Table V m k) : ((hits i z).card:ℝ) = ∑ e, mask (hit i (z e)) := by
    simp only [hits,mask_def,sum_boole]
  simp only [he]
  rw [Q.sum univ (fun z e => mask (hit i (z e)))]
  calc
    _ ≤ ∑ _ : Fin m, (k:ℝ)*a := by
      apply sum_le_sum
      intro e _
      exact any_cost (Q := Q) (F := fun j z => z e j = i) fun j => entry_cost hp e j i
    _ = _ := by simp [mul_assoc]

theorem repeats_cost (ha : 0 ≤ a) (hp : ∀ v, P v ≤ a) (i : V) :
    chance (iid (iid P k) m) (repeatAt i) ≤ (m:ℝ)*k^2*a^2 := by
  rw [show (m:ℝ)*k^2*a^2 = (m:ℝ)*(k*(k*a^2)) by ring]
  unfold repeatAt
  apply any_cost
  intro e
  apply any_cost
  intro j
  apply any_cost
  intro h
  by_cases hj : j ≠ h
  · apply refresh_bound e
    intro z
    simpa [hj] using two_slots ha hp hj i (fun _ => {i})
      (K := 1) (by simp) (by simp)
  simp [chance,hj,mask,sq_nonneg]

def withinRow (i : V) (H : V → Finset V) (z : Table V m k) :=
  ∃ e j h p l, j = p ∧ p ≠ l ∧ h ≠ l ∧ z e j = i ∧ z e l ∈ H (z e h)

def acrossRows (i : V) (H : V → Finset V) (z : Table V m k) :=
  ∃ e f j h p l, e ≠ f ∧ p ≠ l ∧ z e j = i ∧ z f p = i ∧ z f l ∈ H (z e h)

theorem within_cost (ha : 0 ≤ a) (hp : ∀ v, P v ≤ a)
    (hh : ∀ v, (H v).card ≤ K) (i : V) :
    chance (iid (iid P k) m) (withinRow i H) ≤ (m:ℝ)*k^4*K*a^2 := by
  rw [show (m:ℝ)*k^4*K*a^2 = (m:ℝ)*(k*(k*(k*(k*(K*a^2))))) by ring]
  unfold withinRow
  apply any_cost
  intro e
  apply any_cost
  intro j
  apply any_cost
  intro h
  apply any_cost
  intro p
  apply any_cost
  intro l
  by_cases hj : j = p ∧ p ≠ l ∧ h ≠ l
  · obtain ⟨rfl,hjl,hhl⟩ := hj
    apply refresh_bound e
    intro z
    simpa [hjl,hhl] using two_slots ha hp hjl i (fun r => H (r h))
      (fun r => hh _) (fun r x => by rw [update_of_ne hhl])
  simp only [← and_assoc,hj,false_and,chance,drop (not_false),Dist.const]
  positivity

theorem across_cost (ha : 0 ≤ a) (hp : ∀ v, P v ≤ a)
    (hh : ∀ v, (H v).card ≤ K) (i : V) :
    chance (iid (iid P k) m) (acrossRows i H) ≤ (m:ℝ)^2*k^4*K*a^3 := by
  rw [show (m:ℝ)^2*k^4*K*a^3 = (m:ℝ)*(m*(k*(k*(k*(k*(K*a^3)))))) by ring]
  unfold acrossRows
  apply any_cost
  intro e
  apply any_cost
  intro f
  apply any_cost
  intro j
  apply any_cost
  intro h
  apply any_cost
  intro p
  apply any_cost
  intro l
  by_cases hj : e ≠ f ∧ p ≠ l
  · obtain ⟨hef,hpl⟩ := hj
    simp only [ne_eq,hef,hpl,not_false_eq_true,true_and]
    refine (refresh_pair (b := (K:ℝ)*a^2) f
      (fun z x => by rw [update_of_ne hef]) ?_).trans ?_
    · intro z
      simp only [update_self,update_of_ne hef]
      exact two_slots ha hp hpl i (fun _ => H (z e h)) (fun _ => hh _) (by simp)
    calc
      _ ≤ a * (K*a^2) := mul_le_mul_of_nonneg_right (entry_cost hp e j i) (by positivity)
      _ = _ := by ring
  simp only [← and_assoc,hj,false_and,chance,drop (not_false),Dist.const]
  positivity

/-- A clash in one row either repeats the root or uses the same root slot
twice. In the latter case both tested slots differ from the root slot. -/
theorem accidents (ha : 0 ≤ a) (hp : ∀ v, P v ≤ a)
    (hh : ∀ v, (H v).card ≤ K) (hd : 0 < D) :
    chance (iid (iid P k) m)
      (fun z => ¬ (hits i z).card ≤ D ∨ repeatAt i z ∨ clash i H z) ≤
    (m:ℝ)*k*a/D + (m:ℝ)*k^2*a^2 + (m:ℝ)*k^4*K*a^2 + (m:ℝ)^2*k^4*K*a^3 := by
  let Q := iid (iid P k) m
  let big (z : Table V m k) := ¬ (hits i z).card ≤ D
  have split : ∀ z : Table V m k, (big z ∨ repeatAt i z ∨ clash i H z) →
      ((big z ∨ repeatAt i z) ∨ withinRow i H z) ∨ acrossRows i H z := by
    rintro z (h | h | ⟨e,f,j,h,p,l,hjh,hpl,hdiff,hj,hp',hl⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    by_cases he : e = f
    · subst f
      by_cases hjp : j = p
      · exact .inl (.inr ⟨e,j,h,p,l,hjp,hpl,hdiff.resolve_left (not_not.mpr rfl),hj,hl⟩)
      exact .inl (.inl (.inr ⟨e,j,p,hjp,hj,hp'⟩))
    exact .inr ⟨e,f,j,h,p,l,he,hpl,hj,hp',hl⟩
  refine (chance_mono Q split).trans ((chance_pair Q _ _).trans
    (add_le_add ?_ (across_cost ha hp hh i)))
  refine (chance_pair Q _ _).trans (add_le_add ?_ (within_cost ha hp hh i))
  exact (chance_pair Q _ _).trans (add_le_add (hits_cost hp hd i) (repeats_cost ha hp i))

end
end UE.Repair

module
public import OnePool.FiniteProfiles

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Wiring
open scoped Classical
variable {X Y Z : Type} [Fintype X] [DecidableEq X] (v : X → Y) (w : X → Z) {b : ℕ}

omit [DecidableEq X] in
def fibre (v : X → Y) (x : X) := univ.filter (fun y => v y = v x)
def Bounded (v : X → Y) (b : ℕ) := ∀ i, (fibre v i).card ≤ b

omit [DecidableEq X] in
@[simp] theorem fibre_iff {x y : X} : y ∈ fibre v x ↔ v y = v x := by simp [fibre]

omit [DecidableEq X] in
theorem after (hv : Bounded v b) (e : Equiv.Perm X) : Bounded (v ∘ e) b := by
  intro i
  exact le_trans (card_le_card_of_injOn (t:=fibre v (e i)) e
    (fun x hx => (fibre_iff v).mpr ((fibre_iff (v ∘ e) (x:=i) (y:=x)).mp hx)) e.injective.injOn) (hv (e i))

/-- The excluded choices lie on paths of length two, in either order. -/
def hazard (a : X → Y) (w : X → Z) (i : X) :=
  ((fibre w i).biUnion (fibre a)) ∪ ((fibre a i).biUnion (fibre w))

theorem hazard_bound (hv : Bounded v b) (hw : Bounded w b) (i : X) :
    (hazard v w i).card ≤ b*b+b*b := by
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add
    ((card_biUnion_le_card_mul _ _ b fun j _ => hv j).trans (Nat.mul_le_mul_right _ (hw i)))
    ((card_biUnion_le_card_mul _ _ b fun j _ => hw j).trans (Nat.mul_le_mul_right _ (hv i)))

theorem safe {i s : X} (hs : s ∉ hazard v w i) :
    (∀ a, w a = w i → v s ≠ v a) ∧ (∀ a, w a = w s → v i ≠ v a) := by
  constructor
  · intro a ha he
    exact hs (mem_union_left _ (mem_biUnion.mpr ⟨a,(fibre_iff _).mpr ha,(fibre_iff _).mpr he⟩))
  · intro a ha he
    exact hs (mem_union_right _ (mem_biUnion.mpr
      ⟨a,(fibre_iff _).mpr he.symm,(fibre_iff _).mpr ha.symm⟩))

theorem preserves {i s : X} (hs : s ∉ hazard v w i)
    {a c : X} (h : w a = w c) (hne : a ≠ c) (hv : v a ≠ v c) :
    v (Equiv.swap i s a) ≠ v (Equiv.swap i s c) := by
  obtain ⟨hx,hy⟩ := safe v w hs
  have he : w s ≠ w i := fun f => hx s f rfl
  by_cases ha : a = i
  · subst a
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hne.symm (show c ≠ s from fun e => he ((congrArg w e.symm).trans h.symm))]
    exact hx _ h.symm
  by_cases hb : a = s
  · subst a
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (show c ≠ i from fun e => he (h.trans (congrArg w e))) hne.symm]
    exact hy _ h.symm
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  by_cases hc : c = i
  · subst c
    rw [Equiv.swap_apply_left]
    exact (hx _ h).symm
  by_cases hd : c = s
  · subst c
    rw [Equiv.swap_apply_right]
    exact (hy _ h).symm
  rw [Equiv.swap_apply_of_ne_of_ne hc hd]
  exact hv

abbrev Match (X : Type) := Deck (fun _ : X => ())
def switch (e : Match X) (i s : X) : Match X :=
  e * trade (t:=fun _ => ()) (x:=i) (y:=s) rfl

omit [Fintype X] in
theorem inverse (e : Match X) (i s : X) : switch (switch e i s) i s = e := by
  apply deck_ext
  intro z
  change e.val (Equiv.swap i s (Equiv.swap i s z)) = e.val z
  simp

def pairs (w : X → Z) := (univ : Finset (X × X)).filter fun p => w p.1 = w p.2 ∧ p.1 ≠ p.2
def avoid (v : X → Y) (A : Finset (X × X)) :=
  univ.filter (fun e : Match X => ∀ p ∈ A, v (e.val p.1) ≠ v (e.val p.2))

theorem pair_count (hw : Bounded w b) : (pairs w).card ≤ Fintype.card X*b := by
  let g : X × X → Σ _ : X, X := fun z => ⟨z.1,z.2⟩
  have hh : (pairs w).card ≤ (univ.sigma (fibre w)).card := by
    refine card_le_card_of_injOn g (fun z hz => ?_) ?_
    · exact mem_sigma.mpr ⟨mem_univ _, (fibre_iff w).mpr (mem_filter.mp hz).2.1.symm⟩
    · exact Function.Injective.injOn (f:=g) (by rintro ⟨a,c⟩ ⟨i,j⟩; simp [g])
  rw [card_sigma] at hh
  exact hh.trans ((sum_le_sum (fun i _ => hw i)).trans_eq (by simp))


theorem respects (hv : Bounded v b) (hw : Bounded w b)
    {A : Finset (X × X)} (hA : A ⊆ pairs w)
    {i j : X} (hp : (i,j) ∈ pairs w) :
    ((avoid v A).card - (avoid v (insert (i,j) A)).card) *
       (Fintype.card X-(b*b+b*b)) ≤ (avoid v A).card*b := by
  let G := avoid v A
  let H := avoid v (insert (i,j) A)
  let bad := G \ H
  let choices (e : Match X) := univ \ hazard (v ∘ e.val) w i
  let mark (e : Match X) := fibre (v ∘ e.val) j
  let r : (Σ _ : Match X, X) → Σ _ : Match X, X :=
    fun z => ⟨switch z.1 i z.2,z.2⟩
  have hh : H ⊆ G := fun e he => mem_filter.mpr ⟨mem_univ _,fun q hq =>
    (mem_filter.mp he).2 q (mem_insert_of_mem hq)⟩
  have he (e) (h : e ∈ bad) : v (e.val i) = v (e.val j) := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    by_contra ht
    apply hb
    refine mem_filter.mpr ⟨mem_univ _,fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | hm
    · exact ht
    exact (mem_filter.mp ha).2 _ hm
  obtain ⟨hw',hij⟩ := (mem_filter.mp hp).2
  calc
    _ = ∑ _e ∈ bad, (Fintype.card X-(b*b+b*b)) := by
      rw [sum_const,smul_eq_mul,show bad.card = G.card - H.card from card_sdiff_of_subset hh]
    _ ≤ (bad.sigma choices).card := by
      rw [card_sigma]
      refine sum_le_sum fun e _ => ?_
      unfold choices
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      exact Nat.sub_le_sub_left (hazard_bound _ w (after v hv _) hw _) _
    _ ≤ (G.sigma mark).card := by
      refine card_le_card_of_injOn r ?_ ?_
      · rintro ⟨e,s⟩ hz
        obtain ⟨hb,hs⟩ := mem_sigma.mp hz
        have hn := (mem_sdiff.mp hs).2
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(fibre_iff _).mpr ?_⟩
        · intro q hq
          obtain ⟨heq,hne⟩ := (mem_filter.mp (hA hq)).2
          exact preserves (v ∘ e.val) w hn heq hne
            ((mem_filter.mp (mem_sdiff.mp hb).1).2 q hq)
        · have hs' : j ≠ s := fun ht =>
            (safe (v ∘ e.val) w hn).1 j hw'.symm (congrArg (v ∘ e.val) ht.symm)
          change v (e.val (Equiv.swap i s s)) = v (e.val (Equiv.swap i s j))
          rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hij.symm hs']
          exact he e hb
      · rintro ⟨e,s⟩ _ ⟨f,t⟩ _ heq
        have hh' : s = t := congrArg (fun z : Σ _ : Match X, X => z.2) heq
        subst t
        have hh'' : switch e i s = switch f i s := congrArg Sigma.fst heq
        have h'' : e=f := by simpa only [inverse] using congrArg (fun x => switch x i s) hh''
        subst f; rfl
    _ ≤ _ := by
      rw [card_sigma]
      exact (sum_le_sum (fun e _ => after v hv e.val j)).trans_eq (by simp [G])


theorem step (hv : Bounded v b) (hw : Bounded w b)
    {A : Finset (X × X)} (hA : A ⊆ pairs w)
    {p : X × X} (hp : p ∈ pairs w)
    (hn : 2*(b*b+b*b)+4*b+1 ≤ Fintype.card X) :
    exp (-(4*b:ℝ)/Fintype.card X) * (avoid v A).card ≤ ((avoid v (insert p A)).card:ℝ) := by
  let g := ((avoid v A).card:ℝ)
  let h := ((avoid v (insert p A)).card:ℝ)
  let N := (Fintype.card X:ℝ)
  have hm : (avoid v (insert p A)).card ≤ (avoid v A).card :=
    card_le_card fun e he => mem_filter.mpr ⟨mem_univ _, fun q hq =>
      (mem_filter.mp he).2 q (mem_insert_of_mem hq)⟩
  have hn0 : 0 < N := by unfold N; exact_mod_cast (show 0 < Fintype.card X by omega)
  have hx : (g-h)*(N-((b:ℝ)*b+b*b)) ≤ g*b := by
    have hu := Nat.cast_le (α:=ℝ) |>.mpr (respects v w hv hw hA hp)
    rw [Nat.cast_mul,Nat.cast_sub hm,Nat.cast_sub (show b*b+b*b ≤ Fintype.card X by omega),
      Nat.cast_mul,Nat.cast_add,Nat.cast_mul] at hu
    exact hu
  have hb : 2*((b:ℝ)*b+b*b)+4*b+1 ≤ N := by unfold N; exact_mod_cast hn
  have hgh : 0 ≤ g-h := sub_nonneg.mpr (by unfold g h; exact_mod_cast hm)
  have he : g ≤ ((4*b:ℝ)/N + 1) * h := by
    rw [add_mul,div_mul_eq_mul_div,one_mul,← sub_le_iff_le_add,le_div_iff₀ hn0]
    linarith only [hx,mul_nonneg hgh (show 0 ≤ N-2*((b:ℝ)*b+b*b)-4*b by linarith),
      mul_nonneg hgh (show 0 ≤ (b:ℝ) by positivity),show 0 ≤ h*(b:ℝ) by unfold h;positivity]
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact he.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (Nat.cast_nonneg _))

/-- Uniform, positive simplicity probability at any bounded degrees.
The bound is independent of both the number of types and the population. -/
theorem positive (hv : Bounded v b) (hw : Bounded w b)
    (hn : 2*(b*b+b*b)+4*b+1 ≤ Fintype.card X) :
    exp (-4*(b:ℝ)^2) * Fintype.card (Match X) ≤ ((avoid v (pairs w)).card:ℝ) := by
  have h (A : Finset (X × X)) (hA : A ⊆ pairs w) :
      exp (A.card * (-(4*b:ℝ)/Fintype.card X)) * Fintype.card (Match X)
      ≤ ((avoid v A).card:ℝ) := by
    induction A using Finset.induction_on with
    | empty => simp [avoid]
    | @insert p A hp ih =>
      rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_comm
        (exp (A.card * _)),mul_assoc]
      have h' := (insert_subset_iff.mp hA)
      exact (mul_le_mul_of_nonneg_left (ih h'.2) (exp_pos _).le).trans (step v w hv hw h'.2 h'.1 hn)
  have ht := h (pairs w) (Subset.refl _)
  have hn0 : (0:ℝ) < Fintype.card X := by exact_mod_cast (show 0 < Fintype.card X by omega)
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (pair_count w hw)
  rw [Nat.cast_mul] at hl
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonpos_right hl (by
    exact div_nonpos_of_nonpos_of_nonneg (by simp) hn0.le))
  field_simp

end Wiring
end Codes.Density

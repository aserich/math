module
public import ModuleSAT.TwoLimits

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}

def ManyMiss (H : AddSubgroup F) (a : ℝ) (Z : Batch G F k n m) :=
  a * n ≤ ((misses (mat Z).range H).card:ℝ)

theorem deletion_tail (w : Marks G F k) (H : AddSubgroup F) (h : Density M t)
    (hd : Thin D) (ha : 0 < a) :
    Negligible (fun δ n => chance (paired w (n+1) (M n) (D n))
      (fun z => predicted w H z ≤ δ ∧ ManyMiss H a z.1)) := by
  let f (δ : ℝ) (n : ℕ) := ((M n:ℝ)/(n+1:ℝ)) * (δ + budget G k (D n)) / a
  have hf : Negligible f := by
    refine negligible_line (t/a) (fun δ _ => ?_)
    rw [div_mul_eq_mul_div]
    simpa only [f,add_zero] using
      (h.next.mul ((show Tendsto _ _ _ from budget_vanish G k hd.grows).const_add δ)).div_const a
  apply hf.mono
  intro δ hδ
  refine Eventually.of_forall fun n => ?_
  have hp := deletion (n := n+1) w H (M n) (D n) hδ.le
  let p := paired w (n+1) (M n) (D n)
  unfold f
  rw [le_div_iff₀ ha,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← Nat.cast_succ]
  refine le_trans (chance_below p (fun z =>
    mul_nonneg (mask_nn (predicted w H z ≤ δ)) (Nat.cast_nonneg (α := ℝ)
      (misses (mat z.1).range H).card)) ?_) hp
  rintro z _ ⟨hz,he⟩
  rw [keep hz,one_mul]
  exact he

theorem deletion_union (w : Marks G F k) (h : Density M t) (hd : Thin D) (ha : 0 < a) :
    Negligible (fun δ n => chance (paired w (n+1) (M n) (D n))
      (fun z => ∃ H, predicted w H z ≤ δ ∧ ManyMiss H a z.1)) := by
  apply (negligible_sum univ (fun H => deletion_tail w H h hd ha)).mono
  exact fun _ _ => Eventually.of_forall fun _ => chance_boole _ _ _
    (by rintro _ ⟨H,he⟩;exact ⟨H,mem_univ _,he⟩)

theorem paired_first [NeZero n] (w : Marks G F k) (d : ℕ) (f : Batch G F k n m → ℝ) :
    (paired w n m d).E (fun z => f z.1) = (draws w n m).E f := by
  simp only [paired,Dist.prod_E,Dist.const]

theorem paired_prob [NeZero n] (w : Marks G F k) (d : ℕ) (f : Batch G F k n m → Prop) :
    chance (paired w n m d) (fun z => f z.1) = chance (draws w n m) f :=
  paired_first _ _ (fun Z => mask (f Z))

theorem positive_test (w : Marks G F k) (H : AddSubgroup F) (h : Density M t)
    (hd : Thin D) (hp : 0 < pressure w H t) :
    Negligible (fun δ n => chance (paired w (n+1) (M n) (D n))
      (fun z => predicted w H z ≤ δ)) := by
  let c := pressure w H t/2
  have hc : 0 < c := half_pos hp
  have ha := add_pos_of_nonneg_of_pos (hsize_nonneg H) one_pos
  have hu := deletion_tail w H h hd (div_pos hc ha)
  have he := deficit_tail w H h (half_lt_self hp)
  apply (hu.add (negligible_zero (fun _ _ => he))).mono
  intro δ _
  refine Eventually.of_forall fun n => ?_
  rw [← paired_prob _ (D n)]
  refine le_trans (chance_mono _ ?_) (chance_pair _ _ _)
  intro z hz
  by_cases hh : ManyMiss H (c/(hsize H+1)) z.1
  · exact .inl ⟨hz,hh⟩
  right
  have hh' := lt_of_not_ge hh
  rw [div_mul_eq_mul_div,lt_div_iff₀ ha] at hh'
  rw [div_le_iff₀ (by positivity),← Nat.cast_succ]
  dsimp [c] at hh'
  linarith [deficit_count H z.1,Nat.cast_nonneg (α := ℝ) (misses (mat z.1).range H).card]

end
end ModuleSAT


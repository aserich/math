module
public import ModuleSAT.Separation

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

theorem miss_near (w : Marks G F k) (H : AddSubgroup F) (h : Near μ ν a) :
    |miss w H μ - miss w H ν| ≤ k * a := by
  rw [miss,miss,← w.sub]
  apply w.abs_bound
  intro b
  rw [← one_mul (k:ℝ)]
  exact h.iid_bound k zero_le_one fun _ => (abs_of_nonneg (mask_nn _)).le.trans (mask_le _)

theorem term_near (K : AddSubgroup G) (k : ℕ) (ht : 0 ≤ t) (h : Near μ ν a) :
    |max (1 - t*k * escape K μ) 0 - max (1 - t*k * escape K ν) 0| ≤ t*k * a := by
  have hh : |escape K μ - escape K ν| ≤ a := by
    simpa only [escape,chance,one_mul] using h.bound zero_le_one (f := fun U => mask (¬ K ≤ U))
      (fun _ => (abs_of_nonneg (mask_nn _)).le.trans (mask_le _))
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t*k)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

def sepModulus (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F) (t : ℝ) :=
  k + (2*t*k^2 + 1) + (responders p H).card * (t*k)

theorem separation_near (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F)
    (ht : 0 ≤ t) (h : Near μ ν a) :
    |separation p k H t μ - separation p k H t ν| ≤ sepModulus p k H t * a := by
  have hv := variation_diff.trans (add_le_add (update_near (iid p k) ht h).variation_le
    h.variation_le)
  rw [separation,separation,add_sub_add_comm,add_sub_add_comm,← sum_sub_distrib,
    sepModulus,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (miss_near _ _ h) (hv.trans_eq ?_))) ?_)
  · ring
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun K _ =>
    term_near K k ht h)).trans_eq (by rw [nsmul_eq_mul];ring)

def safety (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F) (t : ℝ) (n : ℕ) [NeZero n] :=
  sInf (Set.range (fun z : Counts G n => separation p k H t (empiricalLaw z))) -
    sepModulus p k H t * (2 * Fintype.card (AddSubgroup G) / (n:ℝ))

theorem safety_le (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F) (ht : 0 ≤ t)
    (n : ℕ) [NeZero n] (μ : Law G) : safety p k H t n ≤ separation p k H t μ := by
  obtain ⟨z,hz⟩ := histogram_near μ n
  have hh := (abs_le.mp (separation_near p k H ht hz)).1
  unfold safety
  have he := csInf_le (Set.finite_range
    (fun z : Counts G n => separation p k H t (empiricalLaw z))).bddBelow
    (Set.mem_range_self z)
  linarith

theorem safety_positive (p : Dist (G →+ F)) (hk : 2 ≤ k) (H : AddSubgroup F)
    (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ safety p k H t (n+1) := by
  obtain ⟨a,ha,hh⟩ := separation_gap p hk H ht
  have he : Vanishes (fun n => sepModulus p k H t *
      (2 * (Fintype.card (AddSubgroup G):ℝ) / (n+1:ℝ))) := by
    refine (qn_vanish.left (sepModulus p k H t * (2 * Fintype.card (AddSubgroup G)))).congr ?_
    exact Eventually.of_forall fun _ => by unfold qn;ring
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [(show Tendsto _ _ _ from he).eventually_lt_const (half_pos ha)] with n hn
  obtain ⟨z,_⟩ := histogram_exists (point (⊤ : AddSubgroup G)) (n+1)
  have hc : a ≤ sInf (Set.range (fun z : Counts G (n+1) => separation p k H t (empiricalLaw z))) :=
    le_csInf ⟨_,Set.mem_range_self z⟩ (by rintro _ ⟨y,rfl⟩;exact hh _)
  rw [safety,Nat.cast_succ]
  linarith

end
end ModuleSAT


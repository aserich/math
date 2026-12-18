module
public import UE.Histogram

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}
variable {A : Type} [Fintype A] {L : UE.Dist A} {U : A → UE.Dist V}
  {D' R' : UE.Dist (Row V k)}
variable [DecidableEq A] {z : V → A}

def Separate (z : V → A) (F : Board V) (G : A → Board V) :=
  ∀ S, F S ≤ ∑ a, G a (group z a S)

def bump (G : A → Board V) (a : A) (u : Row V k) (b : A) :=
  G b + if a = b then inside u else 0

def costs (L : UE.Dist A) (U : A → UE.Dist V) (k m : ℕ) (G : A → Board V) :=
  ∑ b, (iid L m).E fun x => pooled (iid (U b) k) (hist x b) (G b)

theorem costs_succ (L : UE.Dist A) (U : A → UE.Dist V) (k m : ℕ)
    (G : A → Board V) :
    costs L U k (m+1) G = L.E fun a => (iid (U a) k).E fun u => costs L U k m (bump G a u) := by
  simp only [costs,iid_succ,hist_cons,Dist.sum]
  apply sum_congr rfl
  intro b _
  apply L.eq
  intro a
  rw [Dist.swap (iid (U a) k)]
  apply Dist.eq
  intro x
  by_cases ha : a = b
  · subst b
    simp [bump,pooled_succ]
  simp [ha,bump]

omit [Fintype V] in
theorem Separate.bump_le {G : A → Board V} (h : Separate z F G)
    {a : A} {u : Row V k} (hu : ∀ i, z (u i) = a) :
    Separate z (F+inside u) (bump G a u) := by
  intro S
  have he : inside u (group z a S) = inside u S := by simp [inside,group,hu]
  simp only [Pi.add_apply,UE.bump,ite_apply,Pi.zero_apply,sum_add_distrib,sum_ite_eq,
    mem_univ,ite_true,he]
  exact add_le_add_left (h _) _

omit [DecidableEq V] in
theorem iid_support {u : Row V k} (hu : 0 < iid P k u) (i : Fin k) : 0 < P (u i) := by
  have hp : (∏ i, P (u i)) ≠ 0 := hu.ne'
  exact lt_of_le_of_ne (P.nn _) (Ne.symm (prod_ne_zero_iff.mp hp i (mem_univ i)))

theorem Separate.pooled_le {G : A → Board V} (h : Separate z F G)
    (hs : ∀ a v, 0 < U a v → z v = a) (L : UE.Dist A) (k m : ℕ) :
    pooled (coalition L U k) m F ≤ costs L U k m G := by
  induction m generalizing F G with
  | zero =>
    simp only [pooled_zero,costs,hist_zero,Dist.const]
    exact (h (topSet F)).trans (sum_le_sum fun _ _ => to_peak _ _)
  | succ m ih =>
    rw [pooled_succ,coalition_E,costs_succ]
    apply L.mono
    intro a
    refine on_pos _ fun u hu => ih (h.bump_le (a := a) fun i => hs a _ (iid_support hu i))

theorem coalition_cost (hs : ∀ a v, 0 < U a v → z v = a) (L : UE.Dist A) (k m : ℕ) :
    (iid (coalition L U k) m).E (hall 1) ≤
      ∑ a, (iid L m).E fun x => volume (U a) k (hist x a) 0 := by
  have h : Separate z (debit V 1) (fun _ => debit V 1) := by
    intro S
    have hc : S.card = ∑ a, (group z a S).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    simp [debit,hc]
  simpa only [volume_zero,pooled,costs] using! h.pooled_le hs L k m

end
end UE


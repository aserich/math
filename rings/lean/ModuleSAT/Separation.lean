module
public import ModuleSAT.CoreGap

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

theorem variation_eq {X : Type} [Fintype X] (p q : Dist X) :
    variation p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_,by rintro rfl;exact variation_zero _⟩
  apply Dist.ext
  intro i
  have he : |p i - q i| ≤ 0 :=
    (single_le_sum (f := fun i => |p i - q i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans_eq h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

def responders (p : Dist (G →+ F)) (H : AddSubgroup F) : Finset (AddSubgroup G) := by
  classical
  exact univ.filter (fun K => ∃ J, Common p K J ∧ H ≤ J)

theorem mem_responders : K ∈ responders p H ↔ ∃ J, Common p K J ∧ H ≤ J := by
  classical
  simp [responders]

def separation (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F) (t : ℝ) (μ : Law G) :=
  miss (iid p k) H μ + variation (update (iid p k) t 0 μ) μ +
    ∑ K ∈ responders p H, max (1 - t*k * escape K μ) 0

theorem separation_ct (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F) (t : ℝ) :
    Continuous (separation p k H t) := by
  refine ((miss_ct _ _).add (continuous_finsetSum _ fun i _ =>
    ((Dist.fn_ct (update_ct _ _ _) i).sub (Dist.fn_ct continuous_id i)).abs)).add ?_
  exact continuous_finsetSum _ fun K _ => (continuous_const.sub
    (continuous_const.mul (Dist.E_ct (fun U => mask (¬ K ≤ U))))).max continuous_const

theorem separation_pos (p : Dist (G →+ F)) (hk : 2 ≤ k) (H : AddSubgroup F)
    (ht : 0 < t) (μ : Law G) : 0 < separation p k H t μ := by
  have hn := miss_nn (iid p k) H μ
  have hv := variation_nn (update (iid p k) t 0 μ) μ
  have hs : 0 ≤ ∑ K ∈ responders p H, max (1 - t*k * escape K μ) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  rcases hv.eq_or_lt with he|he
  · have hf := (variation_eq _ _).mp he.symm
    obtain ⟨K,J,hc,_,hu,hm⟩ := fixed_group p hk ht hf
    rcases hn.eq_or_lt with hh|hh
    · have hK : K ∈ responders p H := mem_responders.mpr ⟨J,hc,(hm H).mp hh.symm⟩
      refine add_pos_of_nonneg_of_pos (add_nonneg hn hv) (sum_pos'
        (fun _ _ => le_max_right _ _) ⟨K,hK,?_⟩)
      simp [(escape_zero K μ).mpr hu]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hh hv) hs
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hn he) hs

theorem separation_exact (hk : 3 ≤ k) (ht : 0 ≤ t)
    (hf : update (iid p k) t 0 μ = μ) (hp : 0 < miss (iid p k) H μ) :
    separation p k H t μ = miss (iid p k) H μ := by
  have he (K) (hK : K ∈ responders p H) : max (1 - t*k * escape K μ) 0 = 0 := by
    obtain ⟨J,hc,hH⟩ := mem_responders.mp hK
    refine max_eq_right (sub_nonpos.mpr (hc.emergence hk ht hf ?_))
    exact (chance_nn _ _).lt_of_ne fun h => hp.ne' (hc.never (by omega)
      ((escape_zero K μ).mp h.symm) hH)
  rw [separation,hf,variation_zero,add_zero,sum_eq_zero he,add_zero]

theorem separation_gap (p : Dist (G →+ F)) (hk : 2 ≤ k) (H : AddSubgroup F)
    (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ, c ≤ separation p k H t μ := by
  simpa only [Set.mem_univ,forall_const] using compact_gap isClosed_univ
    (separation_ct p k H t) (fun μ _ => separation_pos p hk H ht μ)

end
end ModuleSAT


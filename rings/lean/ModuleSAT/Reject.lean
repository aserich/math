module
public import ModuleSAT.DeleteTail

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

def survey [NeZero n] (z : Batch G F k n m × Kernel G n) :=
  empirical (homogeneous z.1 ⊓ z.2)

theorem survey_gap {A : Set (Law G)} (w : Marks G F k)
    (hA : IsClosed A) (hf : Continuous f) (hn : ∀ μ, 0 ≤ f μ)
    (hp : ∀ μ ∈ A, f μ ≠ 0)
    (he : Vanishes (fun n => view w (n+1) (M n) (D n) f)) :
    Vanishes (fun n => chance (paired w (n+1) (M n) (D n)) (fun z => survey z ∈ A)) := by
  obtain ⟨c,hc,hu⟩ := compact_gap hA hf (fun μ hμ => (hn μ).lt_of_ne (hp μ hμ).symm)
  simp_rw [← paired_view] at he
  exact test_zero he hc (fun _ _ => hn _) (fun _ _ _ => hu _)

def unavailable (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F) (δ : ℝ) (μ : Law G) :=
  ∀ J, Attainable p J → H ≤ J → δ ≤ miss (iid p k) J μ

theorem unavailable_closed (p : Dist (G →+ F)) (k : ℕ) (H : AddSubgroup F) (δ : ℝ) :
    IsClosed {μ | unavailable p k H δ μ} := by
  simp only [unavailable,Set.ofPred_forall]
  exact isClosed_iInter fun J => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (miss_ct _ J)

theorem available (p : Dist (G →+ F)) (hk : 3 ≤ k) (h : Density M t)
    (ht : 0 < t) (hd : Thin D) (hs : t < s) (hz : pressure (iid p k) H s = 0)
    (hδ : 0 < δ) :
    Vanishes (fun n => chance (paired (iid p k) (n+1) (M n) (D n))
      (fun z => unavailable p k H δ (survey z))) := by
  let w := iid p k
  have he := (residual_next w h hd).add (flat_test w H h hd.sparse hs hz)
  have he' : Vanishes (fun n => view w (n+1) (M n) (D n)
      (fun μ => residual w t μ + miss w H μ)) := by
    apply he.congr
    exact Eventually.of_forall fun _ => by rw [view_eq,view_eq,view_eq,Dist.add]
  refine survey_gap w (unavailable_closed _ _ _ _) ((residual_ct w t).add (miss_ct w H))
    (fun μ => add_nonneg (residual_nn w t μ) (miss_nn w H μ)) ?_ he'
  intro μ hμ he
  obtain ⟨hr,hm⟩ := (add_eq_zero_iff_of_nonneg (residual_nn w t μ) (miss_nn w H μ)).mp he
  obtain ⟨K,J,hc,_,_,he⟩ := fixed_group p (by omega : 2 ≤ k) ht (residual_fixed ht.le hr)
  exact hδ.not_ge ((hμ J ⟨K,hc⟩ ((he H).mp hm)).trans_eq ((he J).mpr le_rfl))

theorem supported_draws [NeZero n] {Z : Batch G F k n m}
    (h : 0 < draws (iid p k) n m Z) (e : Fin m) (i : Fin k) :
    0 < p ((Z e).1 i) := by
  have he : 0 < rowLaw (iid p k) n (Z e) := iid_positive.mp h e
  rw [rowLaw,Dist.prod_apply] at he
  exact iid_positive.mp (pos_of_mul_pos_left he (Dist.nn _ _)) i

theorem reach_all [NeZero n] {Z : Batch G F k n m}
    (h : 0 < draws (iid p k) n m Z) (hA : Attainable p J) (hh : H ≤ J)
    (hs : sparseGraph δ Z) (he : ¬ ManyMiss J δ Z) : box (Fin m) H ≤ (mat Z).range := by
  obtain ⟨K,hK⟩ := hA
  have ha : Onto (fun e => (Z e).1) K J := fun e i => hK _ (supported_draws h e i)
  have hl := Nat.lt_ceil.mpr (lt_of_not_ge he)
  have hc : Covers (mat Z).range J :=
    release_pins (fun e => (Z e).2) _ ha hs le_rfl hl
  exact fun y hy => hc y (fun e => hh (mem_box.mp hy e))

end
end ModuleSAT


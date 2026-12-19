module
public import ModuleSAT.Mass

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

def Common (p : Dist (G →+ F)) (K : AddSubgroup G) (J : AddSubgroup F) :=
  ∀ α, 0 < p α → K.map α = J

def Attainable (p : Dist (G →+ F)) (J : AddSubgroup F) := ∃ K, Common p K J

theorem incoming_positive {a : Mark G F k} (ha : 0 < w a) (hu : 0 < iid μ k U)
    (i : Fin k) : 0 < inbox w μ (msg a U i) := by
  apply Dist.hit _ (fun _ => Dist.nonneg _ fun _ => sum_nonneg fun _ _ => mask_nn _) ha
  apply Dist.hit _ (fun _ => sum_nonneg fun _ _ => mask_nn _) hu
  exact sum_pos' (fun _ _ => mask_nn _) ⟨i,mem_univ _,by rw [keep rfl];norm_num⟩

omit [Finite G] [Finite F] in
theorem repeated_message (hk : 2 ≤ k) (K : AddSubgroup G)
    (α β : G →+ F) :
    let i : Fin k := ⟨0,by omega⟩
    msg (fun j => if j = i then α else β) (fun _ => K) i = (K.map β).comap α := by
  intro i
  rw [msg,ite_eq_left rfl]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases hj : j = i <;> simp [hj]
  let j : Fin k := ⟨1,by omega⟩
  have hn : j ≠ i := by simp [i,j]
  exact le_trans (by simp [hn]) (le_iSup _ j)

theorem supported_law (p : Dist (G →+ F)) (hk : 2 ≤ k) (ht : 0 < t)
    (he : update (iid p k) t 0 μ = μ) :
    ∃ K, Supported p.supp μ.supp K := by
  obtain ⟨K,hK,hl⟩ := least_site (rates (iid p k) t 0 μ)
  unfold update at he
  rw [he] at hK hl
  refine ⟨K,hK,hl,?_⟩
  intro α hα β hβ
  change 0 < μ ((K.map β).comap α)
  rw [← he]
  apply single_site
  let i : Fin k := ⟨0,by omega⟩
  let a : Mark G F k := fun j => if j = i then α else β
  have ha : 0 < iid p k a := iid_positive.mpr fun j => by
    dsimp [a];split
    · exact hα
    exact hβ
  have hh := incoming_positive ha ((iid_positive (v := fun _ : Fin k => K)).mpr fun _ => hK) i
  have hm : msg a (fun _ => K) i = (K.map β).comap α := repeated_message hk K α β
  rw [hm] at hh
  simpa only [rates,zero_add,Pi.smul_apply,smul_eq_mul] using mul_pos ht hh

theorem Common.never (hc : Common p K J) (hk : 0 < k)
    (hl : ∀ U, 0 < μ U → K ≤ U) (hh : H ≤ J) :
    miss (iid p k) H μ = 0 := by
  refine (eq_on_pos _ (g := fun _ => 0) ?_).trans (Dist.const _ _)
  intro a ha
  refine (eq_on_pos _ (g := fun _ => 0) ?_).trans (Dist.const _ _)
  intro U hu
  apply drop
  apply not_not.mpr
  let i : Fin k := ⟨0,hk⟩
  refine le_trans hh ?_
  rw [← hc _ (iid_positive.mp ha i)]
  exact le_trans (AddSubgroup.map_mono (hl _ (iid_positive.mp hu i))) (le_iSup (fun j => (U j).map (a j)) i)

theorem Common.fails (hc : Common p K J) (μ : Law G) (k : ℕ) (hh : ¬ H ≤ J) :
    μ K ^ k ≤ miss (iid p k) H μ := by
  rw [← iid_mass μ K k,← (iid p k).const (iid μ k (fun _ => K))]
  refine on_pos _ fun a ha => chance_of (F := fun U => ¬ H ≤ reach a U) ?_
  exact fun he => hh (he.trans (iSup_le fun i => (hc _ (iid_positive.mp ha i)).le))

theorem fixed_group (p : Dist (G →+ F)) (hk : 2 ≤ k) (ht : 0 < t)
    (he : update (iid p k) t 0 μ = μ) :
    ∃ K J, Common p K J ∧ 0 < μ K ∧ (∀ U, 0 < μ U → K ≤ U) ∧
      ∀ H, miss (iid p k) H μ = 0 ↔ H ≤ J := by
  obtain ⟨K,hK⟩ := supported_law p hk ht he
  obtain ⟨J,hJ⟩ := hK.common p.supp_nonempty
  have hc : Common p K J := hJ
  refine ⟨K,J,hc,hK.occurs,hK.least,fun H =>
    ⟨fun hz => ?_,hc.never (by omega) hK.least⟩⟩
  by_contra hn
  exact (pow_pos (show 0 < μ K from hK.occurs) k).not_ge ((hc.fails μ k hn).trans_eq hz)

end
end ModuleSAT


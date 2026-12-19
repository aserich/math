module
public import ModuleSAT.Erasure

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {K : AddSubgroup G} {f g : Rate G} {r : ℝ}

theorem lit_mem (k : ℕ) (ht : 0 ≤ t) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    lit (xorRate k u) t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨lit_nn (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _)) ht,
    sub_le_self _ (Real.exp_pos _).le⟩

theorem Component.binary_update (hK : Component w K) (hw : FullMaps w) (hk : 2 ≤ k)
    (ht : 0 ≤ t) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    update w t 0 (binary K hu) = binary K (lit_mem k ht hu) := by
  apply upper_ext
  intro S
  rw [update,site_above (rates_nn _ ht le_rfl _),rates,zero_add,charge_scale,
    hK.binary_charge hw hk hu (by simp [hit,mask]),binary_E]
  by_cases hh : S ≤ K <;> simp [hit,above,mask,hh,lit]

theorem Component.binary_missing (hK : Component w K) (hw : FullMaps w)
    (hk : 2 ≤ k) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    missing w (binary K hu) = cost ⊤ K * u^k := by
  have he := hw.discount (binary K hu)
  rw [firstCost,hK.binary_charge hw hk hu (cost_top _),
    hK.binary_charge hw hk hu (by simp [bill]),bill,binary_E,
    show cost K K = 0 by simp [cost]] at he
  have hz : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply mul_left_cancel₀ hz.ne'
  rw [← he]
  have hu' := xorRate_mul (by omega : 1 ≤ k) u
  linarith [congrArg (cost ⊤ K * ·) hu']

theorem Component.binary_score (hK : Component w K) (hw : FullMaps w) (hk : 2 ≤ k)
    (ht : 0 ≤ t) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    trialLoss w t (binary K hu) = cost ⊤ K * xorScore k t u := by
  rw [hw.trialLoss_eq,hK.binary_missing hw hk,redundant,along,
    show site (t • inbox w (binary K hu)) = binary K (lit_mem k ht hu) by
      simpa only [update,rates,zero_add] using hK.binary_update hw hk ht hu,
    binary_E,firstCost,hK.binary_charge hw hk hu (cost_top _),cost,top_inf_eq,xorScore]
  ring

theorem Component.xor_lower (hK : Component w K) (hw : FullMaps w) (hk : 2 ≤ k) (ht : 0 ≤ t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    cost ⊤ K * xorScore k t u ≤ rankLoss w t := by
  rw [← hK.binary_score hw hk ht hu,trialLoss,rankLoss]
  refine add_le_add (sub_le_sub (trial ht le_rfl ?_) le_rfl) le_rfl
  rw [hK.binary_update hw hk ht hu]
  exact (le_total _ _).imp binary_le binary_le

def xorLoss (k : ℕ) (t : ℝ) := sSup (xorScore k t '' Set.Icc (0:ℝ) 1)

theorem xor_best (k : ℕ) (t : ℝ) :
    IsGreatest (xorScore k t '' Set.Icc (0:ℝ) 1) (xorLoss k t) := by
  have hh : Continuous (xorScore k t) := by unfold xorScore xorRate lit;fun_prop
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hh.continuousOn
  have hb : IsGreatest (xorScore k t '' Set.Icc (0:ℝ) 1) (xorScore k t u) :=
    ⟨⟨u,hu,rfl⟩,by rintro _ ⟨v,hv,rfl⟩;exact hm hv⟩
  rw [xorLoss,hb.csSup_eq]
  exact hb

theorem xorLoss_nn (hk : 2 ≤ k) (t : ℝ) : 0 ≤ xorLoss k t :=
  (xor_best k t).2 ⟨0,⟨le_rfl,zero_le_one⟩,xorScore_zero hk t⟩

theorem FullMaps.bound (hw : FullMaps w) (hk : 2 ≤ k) (ht : 0 ≤ t) :
    rankLoss w t ≤ log (Nat.card F) * xorLoss k t := by
  obtain ⟨u,hu,he⟩ := hw.universal hk ht
  exact he.trans (mul_le_mul_of_nonneg_left ((xor_best k t).2 ⟨u,hu,rfl⟩)
    ((hsize_top (G := F)) ▸ hsize_nonneg (⊤ : AddSubgroup F)))

theorem Component.lower (hK : Component w K) (hw : FullMaps w) (hk : 2 ≤ k) (ht : 0 ≤ t) :
    cost ⊤ K * xorLoss k t ≤ rankLoss w t := by
  obtain ⟨u,hu,he⟩ := (xor_best k t).1
  rw [← he]
  exact hK.xor_lower hw hk ht hu

theorem Isos.exact (hw : Isos w) (hk : 2 ≤ k) (ht : 0 ≤ t) :
    rankLoss w t = log (Nat.card F) * xorLoss k t := by
  refine le_antisymm (hw.full.bound hk ht) ?_
  have he := hw.component.lower hw.full hk ht
  rw [cost_bot,hsize_top,hw.size (by omega)] at he
  exact he

end
end ModuleSAT

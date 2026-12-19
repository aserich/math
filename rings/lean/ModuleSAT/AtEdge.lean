module
public import ModuleSAT.XorThreshold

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

def crossed (k : ℕ) (t u : ℝ) :=
  t * xorRate k u - lit (xorRate k u) t -
    (k-1 : ℝ) * t * u^(k-1) * lit (xorRate k u) t

theorem FullMaps.crossed_pos (hw : FullMaps w) (hk : 3 ≤ k) (ht : 0 ≤ t)
    (hf : update w t 0 μ = μ) (hs : 0 < trialLoss w t μ) :
    1 ≤ t*k * escape ⊤ μ ∧ 0 < crossed k t (escape ⊤ μ) := by
  have hn := hs.trans_le (hw.trialLoss_le ht hf)
  have ht' := pos_of_mul_pos_left hn (missing_nn w μ)
  have hd := pos_of_mul_pos_right hn ht
  have hp : 0 < escape ⊤ μ := by
    refine lt_of_le_of_ne (chance_nn μ _) fun h => ?_
    have he := hd.trans_le (hw.missing_le μ)
    rw [← h,zero_pow (show k ≠ 0 by omega),mul_zero] at he
    exact lt_irrefl _ he
  let r := xorRate k (escape ⊤ μ)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr : 0 < r := mul_pos hk' (pow_pos hp _)
  constructor
  · have he := (hw.lit ht hf).trans (lit_le _ _)
    rw [xorRate,← mul_assoc] at he
    have hu := he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le
      (show escape ⊤ μ ≤ 1 from chance_le _ _) (show 2 ≤ k-1 by omega)) (mul_nonneg ht hk'.le))
    rw [sq,← mul_assoc] at hu
    exact le_of_mul_le_mul_right (by rw [one_mul];exact hu) hp
  have h0 := redundancy_bound (inbox_nn w μ) ht' hr (hw.hazards μ)
  rw [update,rates,zero_add] at hf
  rw [hf,hw.discount μ] at h0
  rw [hw.trialLoss_eq] at hs
  have he := (mul_lt_mul_of_pos_left (sub_pos.mp hs) (mul_pos hr (lit_pos hr ht'))).trans_le h0
  apply pos_of_mul_pos_right (a := (k:ℝ) * missing w μ) _ (mul_pos hk' hd).le
  unfold crossed
  dsimp only [r,xorRate] at he ⊢
  linarith

def edgeSet (w : Marks G F k) :=
  {t : ℝ | ∃ μ, update w t 0 μ = μ ∧ 1 ≤ t*k * escape ⊤ μ ∧ 0 ≤ crossed k t (escape ⊤ μ)}

theorem edge_closed (w : Marks G F k) : IsClosed (edgeSet w) := by
  let A := {a : ℝ × Law G | update w a.1 0 a.2 = a.2 ∧
    1 ≤ a.1*k * escape ⊤ a.2 ∧ 0 ≤ crossed k a.1 (escape ⊤ a.2)}
  have he : edgeSet w = Prod.fst '' A := by
    ext t
    exact ⟨by rintro ⟨μ,hμ⟩;exact ⟨(t,μ),hμ,rfl⟩,by rintro ⟨⟨t,μ⟩,hμ,rfl⟩;exact ⟨μ,hμ⟩⟩
  have hc : Continuous fun a : ℝ × Law G => escape ⊤ a.2 :=
    (Dist.E_ct (hit ⊤)).comp continuous_snd
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  simp only [A,Set.ofPred_and]
  refine (isClosed_eq ?_ continuous_snd).inter
    ((isClosed_le continuous_const ?_).inter (isClosed_le continuous_const ?_))
  · exact site_ct.comp (continuous_const.add
      (continuous_fst.smul ((inbox_ct w).comp continuous_snd)))
  · exact (continuous_fst.mul continuous_const).mul hc
  unfold crossed lit xorRate
  fun_prop

theorem FullMaps.edge (hw : FullMaps w) (hk : 3 ≤ k) (ht : 0 ≤ t)
    (hl : 0 < rankLoss w t) : t ∈ edgeSet w := by
  obtain ⟨μ,hf,hb,_⟩ := chosen w ht le_rfl
  rw [rankLoss,← hb] at hl
  obtain ⟨h₁,h₂⟩ := hw.crossed_pos hk ht hf hl
  exact ⟨μ,hf,h₁,h₂.le⟩


theorem at_or_above {A : Set ℝ} (hc : IsClosed A) (t : ℝ) :
    t ∈ A ∨ ∃ s > t, s ∉ A := by
  by_cases ht : t ∈ A
  · exact .inl ht
  right
  have hh := Metric.isOpen_iff.mp hc.isOpen_compl t ht
  obtain ⟨ε,hε,he⟩ := hh
  exact ⟨t+ε/2,lt_add_of_pos_right _ (half_pos hε),he (by
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hε)]
    exact half_lt_self hε)⟩

theorem FullMaps.tight (hw : FullMaps w) (hk : 3 ≤ k)
    (ht : 0 < t) (hx : t ∈ xorBand k) (he : t ∈ edgeSet w) :
    ∃ μ, update w t 0 μ = μ ∧ 0 < escape ⊤ μ ∧ ModuleSAT.hazards w ⊤ μ = xorRate k (escape ⊤ μ) := by
  obtain ⟨μ,hf,hp,hc⟩ := he
  have hu : 0 < escape ⊤ μ :=
    pos_of_mul_pos_right (one_pos.trans_le hp) (mul_nonneg ht.le (Nat.cast_nonneg _))
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have he := hx.2 (escape ⊤ μ) ⟨hu.le,chance_le _ _⟩
  have hl := hw.lit ht.le hf
  have hh : escape ⊤ μ = ModuleSAT.lit (xorRate k (escape ⊤ μ)) t := by
    refine le_antisymm hl (le_of_mul_le_mul_left ?_
      (mul_pos (mul_pos (sub_pos.mpr hk') ht) (pow_pos hu (k-1))))
    rw [xorScore,show escape ⊤ μ^k = escape ⊤ μ^(k-1) * escape ⊤ μ by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ k by omega)]] at he
    unfold crossed at hc
    linarith
  refine ⟨μ,hf,hu,?_⟩
  have hd := predict_eq w ht.le ⊤ μ
  rw [hf] at hd
  conv_lhs at hh => rw [escape_eq ⊤ μ,← hd,predict]
  unfold ModuleSAT.lit at hh
  simp only [sub_right_inj,Real.exp_eq_exp,neg_inj] at hh
  exact mul_left_cancel₀ ht.ne' hh

end
end ModuleSAT


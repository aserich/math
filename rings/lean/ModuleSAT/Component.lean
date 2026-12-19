module
public import ModuleSAT.Saturated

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

theorem hsize_strict (h : S < T) : hsize S < hsize T :=
  sub_pos.mp (log_two.trans_le (hsize_gap h))

theorem hsize_rigid (h : S ≤ T) (he : hsize T ≤ hsize S) : S = T :=
  h.eq_or_lt.resolve_right fun hl => he.not_gt (hsize_strict hl)

theorem comap_size (h : (⊤ : AddSubgroup G).map α = ⊤) (J : AddSubgroup F) :
    hsize (J.comap α) = log (Nat.card G) - log (Nat.card F) + hsize J := by
  have he := slice_cost ⊤ α J
  rw [h,top_sup_eq,cost,top_inf_eq,hsize_top,hsize_top] at he
  linarith

theorem third_slot (hk : 3 ≤ k) (i j : Fin k) : ∃ l, i ≠ l ∧ j ≠ l := by
  have hh : ({i,j} : Finset (Fin k)).card < (univ : Finset (Fin k)).card := by
    refine lt_of_le_of_lt (card_insert_le _ _) ?_
    rw [card_singleton,card_univ,Fintype.card_fin];exact hk
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card hh
  simp at hl
  exact ⟨l,Ne.symm hl.1,Ne.symm hl.2⟩

theorem FullMaps.equal_others (hw : FullMaps w) (ha : 0 < w a₁)
    {i j : Fin k} (hji : j ≠ i)
    (hm : hsize (msg a₁ (fun _ => K) i) ≤ hsize K) :
    K.map (a₁ j) = omitAt a₁ (fun _ => K) i := by
  refine hsize_rigid ?_ ?_
  · unfold omitAt reach
    refine le_trans ?_ (le_iSup _ j)
    rw [Function.update_of_ne hji]
  have he := hsize_mono (AddSubgroup.le_comap_map (a₁ j) K)
  rw [comap_size (hw _ ha j)] at he
  rw [msg,comap_size (hw _ ha i)] at hm
  linarith

theorem FullMaps.common_row (hw : FullMaps w) (ha : 0 < w a₁) (hk : 3 ≤ k)
    (hm : ∀ i, hsize (msg a₁ (fun _ => K) i) ≤ hsize K) :
    ∃ J : AddSubgroup F, ∀ i, K.map (a₁ i) = J ∧ J.comap (a₁ i) = K := by
  let i₀ : Fin k := ⟨0,by omega⟩
  have he (i : Fin k) : K.map (a₁ i) = K.map (a₁ i₀) := by
    obtain ⟨l,hi,h₀⟩ := third_slot hk i i₀
    exact (hw.equal_others ha hi (hm l)).trans (hw.equal_others ha h₀ (hm l)).symm
  refine ⟨K.map (a₁ i₀),fun i => ⟨he i,?_⟩⟩
  obtain ⟨j,hj,_⟩ := third_slot hk i i₀
  apply Eq.symm
  refine hsize_rigid (AddSubgroup.map_le_iff_le_comap.mp (he i).le) ?_
  rw [← he j,hw.equal_others ha hj.symm (hm i)]
  exact hm i

theorem proper_max (hp : 0 < escape ⊤ μ) :
    ∃ K : AddSubgroup G, 0 < μ K ∧ K ≠ ⊤ ∧
      ∀ S, 0 < μ S → S ≠ ⊤ → hsize S ≤ hsize K := by
  classical
  let A := univ.filter (fun S => 0 < μ S ∧ S ≠ ⊤)
  obtain ⟨U,hu,hn⟩ := chance_pos.mp hp
  have hh : A.Nonempty := ⟨U,mem_filter.mpr ⟨mem_univ _,hu,mt top_le_iff.mpr hn⟩⟩
  obtain ⟨K,hK,hm⟩ := A.exists_max_image hsize hh
  exact ⟨K,(mem_filter.mp hK).2.1,(mem_filter.mp hK).2.2,fun S hS hs =>
    hm S (mem_filter.mpr ⟨mem_univ _,hS,hs⟩)⟩

theorem FullMaps.alternative (hw : FullMaps w) (hk : 3 ≤ k) :
    (∃ K ≠ ⊤, Component w K) ∨ ∃ s > xorThreshold k, rankLoss w s = 0 := by
  have hp := xor_positive (by omega : 2 ≤ k)
  rcases at_or_above (edge_closed w) (xorThreshold k) with h|⟨s,hs,hh⟩
  · obtain ⟨μ,hf,hμ,he⟩ := hw.tight hk hp (xor_mem (by omega)) h
    obtain ⟨K,hK,hn,hm⟩ := proper_max hμ
    exact .inl ⟨K,hn,fun a ha => hw.common_row ha hk fun i =>
      hm _ (fixed_msg hp hf ha hK i) (hw.proper_msg he ha hK hn i)⟩
  have h0 := hp.le.trans hs.le
  exact .inr ⟨s,hs,le_antisymm (not_lt.mp fun hl => hh (hw.edge hk h0 hl)) (rankLoss_nn _ h0)⟩

theorem FullMaps.delay (hw : FullMaps w) (hk : 3 ≤ k)
    (hn : ∀ K, Component w K → K = ⊤) :
    ∃ s > xorThreshold k, rankLoss w s = 0 :=
  (hw.alternative hk).resolve_left (by rintro ⟨K,hK,h⟩;exact hK (hn _ h))

end
end ModuleSAT


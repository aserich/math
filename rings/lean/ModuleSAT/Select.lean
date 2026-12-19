module
public import ModuleSAT.Bethe

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

/-- Compact ascent, with mean log size as strict tie breaker. -/
theorem ascend (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (h : Below μ (update w t x μ) ∨ Below (update w t x μ) μ) :
    ∃ ν, update w t x ν = ν ∧ score w t x μ ≤ score w t x ν := by
  let B := update w t x
  let J := score w t x
  have hc : IsClosed {ν | J μ ≤ J ν} := isClosed_le continuous_const (score_ct _ _ _)
  have hc' := Dist.E_ct (hsize (G := G))
  rcases h with h|h
  · have hk : IsCompact ({ν | J μ ≤ J ν} ∩ {ν | Below ν (B ν)}) :=
      (hc.inter (closed_below continuous_id (update_ct w t x))).isCompact
    obtain ⟨ν,⟨hν,hn⟩,hm⟩ := hk.exists_isMaxOn ⟨μ,le_refl (J μ),h⟩ hc'.continuousOn
    refine ⟨ν,(Below.rigid hn ?_).symm,hν⟩
    change J μ ≤ J ν at hν
    exact hm (a := B ν) ⟨le_trans hν (ordered_step w ht hx rfl (.inl hn)),
      update_order w ht hx hn⟩
  have hk : IsCompact ({ν | J μ ≤ J ν} ∩ {ν | Below (B ν) ν}) :=
    (hc.inter (closed_below (update_ct w t x) continuous_id)).isCompact
  obtain ⟨ν,⟨hν,hn⟩,hm⟩ := hk.exists_isMinOn ⟨μ,le_refl (J μ),h⟩ hc'.continuousOn
  refine ⟨ν,Below.rigid hn ?_,hν⟩
  change J μ ≤ J ν at hν
  exact hm (a := B ν) ⟨le_trans hν (ordered_step w ht hx rfl (.inr hn)),
    update_order w ht hx hn⟩

theorem fixed_exists (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    ∃ ν, update w t x ν = ν := by
  have he : Below (point ⊥) (update w t x (point ⊥)) := by
    intro f hf
    rw [point_E]
    exact (Dist.const _ _).symm.trans_le (Dist.mono _ fun _ => hf bot_le)
  obtain ⟨ν,hν,_⟩ := ascend w ht hx (.inl he)
  exact ⟨ν,hν⟩

theorem chosen (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    ∃ μ, update w t x μ = μ ∧ score w t x μ = best w t x ∧
      ∀ ν, update w t x ν = ν → score w t x ν ≤ score w t x μ := by
  have hk : IsCompact {μ | update w t x μ = μ} :=
    (isClosed_eq (update_ct _ _ _) continuous_id).isCompact
  obtain ⟨μ,hμ,hm⟩ := hk.exists_isMaxOn (fixed_exists w ht hx) (score_ct w t x).continuousOn
  refine ⟨μ,hμ,?_,fun ν hv => hm (a := ν) hv⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨μ,hμ,rfl⟩,by rintro _ ⟨ν,hν,rfl⟩; exact hm hν⟩

theorem best_bound (ht : 0 ≤ t) (hx : 0 ≤ x) (h : update w t x μ = μ) :
    score w t x μ ≤ best w t x := by
  obtain ⟨ν,_,he,hm⟩ := chosen w ht hx
  exact (hm μ h).trans_eq he

theorem trial (ht : 0 ≤ t) (hx : 0 ≤ x)
    (h : Below μ (update w t x μ) ∨ Below (update w t x μ) μ) :
    score w t x μ ≤ best w t x := by
  obtain ⟨ν,hν,h'⟩ := ascend w ht hx h
  exact h'.trans (best_bound ht hx hν)

theorem best_support (ht : 0 ≤ t) (hx : 0 ≤ x) (hs : 0 ≤ s) (hy : 0 ≤ y)
    (he : update w t x μ = μ)
    (h : rates w s y μ ≤ rates w t x μ ∨ rates w t x μ ≤ rates w s y μ) :
    score w t x μ - (s-t) * gain w μ - charge (y-x) (bill μ) ≤ best w s y := by
  have hn := rates_nn w ht hx μ
  have hn' := rates_nn w hs hy μ
  have ho := h.imp Freer.of_le Freer.of_le
  have ha := site_support hn hn' ho
  have hb : Below μ (update w s y μ) ∨ Below (update w s y μ) μ := by
    have hr : Below (update w t x μ) (update w s y μ) ∨ Below (update w s y μ) (update w t x μ) :=
      ho.imp (fun e => e.site_le hn hn') (fun e => e.site_le hn' hn)
    rwa [he] at hr
  refine le_trans ?_ (trial hs hy hb)
  change site (rates w t x μ) = μ at he
  rw [he,charge_diff,rates,rates,charge_left,charge_left,charge_scale,charge_scale] at ha
  unfold score update rates
  rw [charge_diff]
  rw [rates] at he
  rw [he]
  linarith


theorem best_init (w : Marks G F k) (hx : 0 ≤ x) : best w 0 x = (site x).E hsize := by
  obtain ⟨μ,_,he,_⟩ := chosen w le_rfl hx
  simpa [score,update,rates] using he.symm

theorem best_back (ht : 0 ≤ t) (hx : 0 ≤ x) (hs : 0 ≤ s)
    (he : update w t x μ = μ) :
    score w t x μ - (s-t) * gain w μ ≤ best w s x := by
  have hh : rates w s x μ ≤ rates w t x μ ∨ rates w t x μ ≤ rates w s x μ := by
    rcases le_total s t with h|h
    · exact .inl (add_le_add le_rfl (smul_le_smul_of_nonneg_right h (inbox_nn w μ)))
    exact .inr (add_le_add le_rfl (smul_le_smul_of_nonneg_right h (inbox_nn w μ)))
  simpa [charge] using best_support ht hx hs hx he hh

theorem best_forward (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : x ≤ y)
    (he : update w t x μ = μ) :
    score w t x μ - charge (y-x) (bill μ) ≤ best w t y := by
  simpa using best_support ht hx ht (hx.trans hy) he (Or.inr (add_le_add hy le_rfl))

theorem best_le (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    best w t x ≤ log (Nat.card G) := by
  obtain ⟨μ,hm,he,_⟩ := chosen w ht hx
  have h := best_back ht hx le_rfl hm
  rw [best_init _ hx] at h
  have hu : (site x).E hsize ≤ log (Nat.card G) :=
    ((site x).mono fun _ => hsize_mono le_top).trans_eq
      (((site x).const _).trans hsize_top)
  linarith [mul_nonneg ht (gain_nn w μ)]

theorem best_lower (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (site x).E hsize - t * log (Nat.card F) ≤ best w t x := by
  obtain ⟨μ,hm,he,_⟩ := chosen w le_rfl hx
  rw [best_init w hx] at he
  have h := best_back le_rfl hx ht hm
  linarith [mul_le_mul_of_nonneg_left (gain_le w μ) ht]

theorem best_close (w : Marks G F k) (hx : 0 ≤ x) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    best w t x - best w s x ≤ |s-t| * log (Nat.card F) := by
  obtain ⟨μ,hm,he,_⟩ := chosen w ht hx
  have hh := best_back ht hx hs hm
  linarith [mul_le_mul (le_abs_self (s-t)) (gain_le w μ) (gain_nn w μ) (abs_nonneg _)]

end
end ModuleSAT


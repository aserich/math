module
public import UE.Excess
public import UE.Orbit

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable {M : ℕ → ℕ}

/-- A monotone witness that raises the cost by at least r in conditional
expectation. It need not be a function of the Hall statistic. -/
structure RowGrowth (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k : ℕ)
    (G : ∀ m, Table V m k → ℝ) (Q : ∀ m, Table V m k → Prop) (r : ℝ) : Prop where
  lower : ∀ m x, hall 1 x ≤ G m x
  mono : ∀ m x, Q m x → ∀ e : Row V k, Q (m+1) (Fin.cons e x)
  gain : ∀ m x, G m x + r * mask (Q m x) ≤
    (iid (uniformLaw V) k).E (fun e => G (m+1) (Fin.cons e x))

/-- Accumulating a persistent gain and retaining just its positive part.
This comparison works with a fixed, finite number of inserted rows. -/
theorem RowGrowth.iterate {G : ∀ m, Table V m k → ℝ} {Q : ∀ m, Table V m k → Prop}
    (h : RowGrowth V k G Q a) (ha : 0 ≤ a) (s : ℝ) (m l : ℕ) :
    (draw V k m).E (fun x => max 0 (G m x + l * (a * mask (Q m x)) - s)) ≤
    (draw V k (m+l)).E (fun x => max 0 (G (m+l) x - s)) := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,m.add_right_comm l 1]
    refine le_trans ?_ (ih (m+1))
    unfold draw
    rw [iid_succ _ m,Dist.swap]
    apply Dist.mono
    intro x
    refine max_le (Dist.nonneg _ (fun _ => le_max_left ..)) ?_
    have hinc (e : Row V k) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mask_mono (fun hq => h.mono m x hq e)) ha)
      (Nat.cast_nonneg (α := ℝ) l)
    refine le_trans ?_ ((iid (uniformLaw V) k).mono (f :=
      fun e => G (m+1) (Fin.cons e x) + l * (a * mask (Q m x)) - s)
      (fun e => (sub_le_sub (add_le_add le_rfl (hinc e)) le_rfl).trans (le_max_right 0 _)))
    rw [Dist.sub,Dist.add,Dist.const,Dist.const,Nat.cast_succ]
    linarith only [h.gain m x]

theorem RowGrowth.deviation {G : ∀ m, Table V m k → ℝ} {Q : ∀ m, Table V m k → Prop}
    (h : RowGrowth V k G Q a) (ha : 0 ≤ a) (b c : ℝ) (m l : ℕ) :
    (b+l*a-c) * chance (draw V k m) (Q m) ≤
    (draw V k (m+l)).E (fun x => max 0 (G (m+l) x - c)) +
    (draw V k m).E (fun x => |hall 1 x - b|) := by
  refine le_trans ?_ (add_le_add (h.iterate ha c m l) le_rfl)
  rw [chance,← Dist.left,← Dist.add]
  apply Dist.mono
  intro x
  by_cases hx : Q m x
  · rw [keep hx,mul_one,mul_one]
    linarith only [h.lower m x,neg_le_abs (hall 1 x - b),le_max_right 0 (G m x + l*a-c)]
  rw [drop hx,mul_zero]
  exact add_nonneg (le_max_left ..) (abs_nonneg _)

theorem HasRate.plus {L : ℕ → ℕ} (hm : HasRate M c) (hl : HasRate L b) :
    HasRate (fun n => M n + L n) (c+b) := by
  unfold HasRate at *
  simpa only [Nat.cast_add,add_div] using hm.add hl

/-- The right secant can be made strictly smaller than any proposed gain
above the derivative. The maximizing branch need only be continuous. -/
theorem right_rate (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hy : z < y) (ha : survival y ^ k < a) :
    ∃ b : ℝ, 0 < b ∧ excessLimit k (density k y + b) < excessLimit k (density k y) + b*a := by
  have hx : UpperBranch k z := ⟨hz,he.ge⟩
  have ht : Continuous (fun t => survival t ^ k) :=
    (continuous_const.sub (continuous_exp.comp continuous_id.neg)).pow k
  obtain ⟨u,hyu,hu⟩ := ((show ∀ᶠ u in 𝓝[>] y, y < u from self_mem_nhdsWithin).and
    (ht.continuousWithinAt (s := Set.Ioi y) (x := y) |>.eventually (gt_mem_nhds ha))).exists
  have hyu' : y < u := hyu
  have hv := hy.trans hyu'
  have hb := density_inc hk hx hy.le hv.le hyu'
  refine ⟨_,sub_pos.mpr hb,?_⟩
  rw [add_sub_cancel,excess_branch hk (hx.mono hv.le),reward]
  have hs := surv (hz.trans hv)
  have hc := (excess_max hk (density k y)).1 _ ⟨hs.1.le,hs.2.le⟩
  linarith only [hc,mul_lt_mul_of_pos_left (show survival u ^ k < a from hu) (sub_pos.mpr hb)]


abbrev RowStatistic (k : ℕ) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (m : ℕ), Table V m k → ℝ

def UpperExcess {k : ℕ} (G : RowStatistic k) : Prop :=
  ∀ {M : ℕ → ℕ} {c : ℝ}, 0 ≤ c → HasRate M c → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n →
      (draw V k (M n)).E (fun x => max 0 (G V (M n) x - excessLimit k c*n)) ≤ δ*n

/-- A witness with gain strictly above the right-hand slope is unlikely,
uniformly over the choice of witness and the set of vertices. -/
theorem witness_bound {G : RowStatistic k} (hG : UpperExcess G) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate M (density k y)) (ha : survival y ^ k < a) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ Q : ∀ m, Table V m k → Prop, RowGrowth V k (G V) Q a →
      chance (draw V k (M n)) (Q (M n)) ≤ δ := by
  obtain ⟨b,hb,hb'⟩ := right_rate hk hz he hy ha
  have ha' := (pow_pos (surv (hz.trans hy)).1 k).trans ha
  let c := density k y
  have hc : 0 < c := density_pos (by omega) (hz.trans hy)
  let r := (excessLimit k c + b*a - excessLimit k (c+b))/2
  have hr : 0 < r := half_pos (sub_pos.mpr hb')
  have ht := half_pos (mul_pos hr hd)
  filter_upwards [hG (add_pos hc hb).le (hm.plus (atRate_law hb.le)) ht,
      excess_L1 hk hc.le hm ht,(size_top.const_mul_atTop hr).eventually (eventually_ge_atTop a),
      eventually_gt_atTop 0] with n hu hl hn hn'
  intro V _ _ _ hv Q hQ
  have hm' : Flat (uniformLaw V) n := hv ▸ flat_unif
  have hm'' := hl _ hm'
  have hg := hu hv
  have h := hQ.deviation ha'.le (excessLimit k c*n) (excessLimit k (c+b)*n) (M n) (atRate b n)
  have hgap : r*n ≤ excessLimit k c*n + atRate b n*a - excessLimit k (c+b)*n := by
    change a ≤ r*n at hn
    unfold r at hn ⊢
    linarith only [hn,mul_le_mul_of_nonneg_right (atRate_ge b n) ha'.le]
  apply le_of_mul_le_mul_left _ (mul_pos hr (Nat.cast_pos.mpr hn'))
  exact (mul_le_mul_of_nonneg_right hgap (chance_nn _ _)).trans
    (h.trans ((add_le_add hg hm'').trans_eq (by ring)))

def backbone (x : Table V m k) := topSet (grant (debit V 1) inside x)

def fraction (x : Table V m k) := rateIn (uniformLaw V) (backbone x)

theorem fraction_mem (x : Table V m k) : fraction x ∈ Set.Icc (0:ℝ) 1 :=
  rate_mem _ _

theorem fraction_def (x : Table V m k) : fraction x = (backbone x).card/(Fintype.card V:ℝ) :=
  mass_unif _

theorem fraction_mono (x : Table V m k) (e : Row V k) :
    fraction x ≤ fraction (Fin.cons e x : Table V (m+1) k) := by
  apply rate_mono
  rw [backbone,backbone,grant_cons]
  exact (legal_debit.grant inside_gain x).mono (inside_gain _)

theorem conditional_step (x : Table V m k) :
    (iid (uniformLaw V) k).E (fun e => hall 1 (Fin.cons e x : Table V (m+1) k)) =
    hall 1 x + (fraction x)^k := by
  simp only [hall,grant_cons,(legal_debit.grant inside_gain x).step (inside_gain _),
    Dist.add,Dist.const,inside_E]
  rfl

theorem excess_row_growth (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ) (b : ℝ) :
    RowGrowth V k (fun _ x => hall 1 x) (fun _ x => b ≤ fraction x ^ k) b := by
  refine ⟨fun _ _ => le_rfl,fun _ x hx e => hx.trans
    (pow_le_pow_left₀ (fraction_mem x).1 (fraction_mono x e) k),?_⟩
  intro m x
  rw [conditional_step]
  by_cases h : b ≤ fraction x ^ k
  · rw [keep h,mul_one]; exact add_le_add le_rfl h
  rw [drop h,mul_zero]
  exact add_le_add le_rfl (pow_nonneg (fraction_mem _).1 _)

theorem hall_upper_excess (hk : 3 ≤ k) :
    UpperExcess (k := k) (fun _ _ _ _ _ x => hall 1 x) := by
  intro M c hc hm δ hd
  filter_upwards [excess_L1 hk hc hm hd] with n hl
  intro V _ _ _ hv
  have hv' : Flat (uniformLaw V) n := hv ▸ flat_unif
  exact (Dist.mono _ (fun x => max_le (abs_nonneg _) (le_abs_self _))).trans (hl _ hv')

set_option maxHeartbeats 600000 in
theorem fraction_upper (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate M (density k y)) (ha : survival y ^ k < a) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n →
      chance (draw V k (M n)) (fun x => a ≤ fraction x ^ k) ≤ δ := by
  filter_upwards [witness_bound (k := k) (G := fun _ _ _ _ _ x => hall 1 x) (hall_upper_excess hk) hk hz he hy hm ha hd] with n hn
  intro V _ _ _ hv
  exact hn (V := V) hv (fun _ x => a ≤ fraction x ^ k) (excess_row_growth V k a)

end
end UE

module
public import UE.PartialAllocation

@[expose] public section
namespace UE.Partial
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}

variable {d : Market k} {i : ℕ}

theorem rigid_tail (W : Rules A M k) (hk : 0 < k) (hc : 0 ≤ c)
    {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (hw : Ceiling k c (reward k c u))
    (h0 : 0 < p) (hp : p < u) (ht : 0 < t) (hs : 0 < s) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {l : ℕ}, s*n ≤ (l:ℝ) →
      chance (game W V (atRate c n + l)) (fun X => ¬rigid W p t X) ≤ ε := by
  obtain ⟨a,ha,hf⟩ := fresh W hk h0 ht
  have hL := log_natCast_nonneg (Fintype.card A)
  obtain ⟨b,hb,hbl⟩ := price_near_one (show 0 < a*s/8 by positivity) hL
  obtain ⟨v,hv,hv'⟩ := exists_between hp
  let e := ε/3
  have he' : 0 < e := by unfold e;positivity
  let r := (1-b)*(v-p)
  have hr : 0 < r := mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr hv)
  have hrl : r ≤ 1-b := mul_le_of_le_one_right (sub_nonneg.mpr hb.2.le)
    (by linarith only [h0,hv',hu.2])
  obtain ⟨d,hd,hd'⟩ := tune hk (Set.Ioo_subset_Icc_self hb) hc
    (Nat.cast_nonneg (α := ℝ) k) hr he'
  have hu' : 0 < a*s := mul_pos ha hs
  filter_upwards [lead_high hc hk hu hw hb.2 hv' he',
      tariff_small A d hc (show 0 < a*s/4 by positivity),
      exp_small (half_pos hu') he'] with n hn hm he''
  intro V _ _ _ hn' l hl
  let m := atRate c n
  let G (x : Table V m k) := (1-b)*v*n ≤ lead b x ∧ d.regret x ≤ r*n
  have hp' : chance (draw V k m) (fun x => ¬G x) ≤ e+e := by
    have hh := hd' (V := V) (m := m) (by rw [hn'];exact atRate_le hc n) (regular_light k)
    rw [hn'] at hh
    refine le_trans (chance_mono _ ?_) ((chance_pair _ _ _).trans (add_le_add (hn hn') hh))
    intro x h
    exact or_iff_not_imp_left.mpr fun h' => lt_of_not_ge (fun hu => h ⟨le_of_not_gt h',hu⟩)
  refine le_trans (expose_average hf d (hd.symm ▸ hb.2) he'.le l G ?_ ?_)
    (by unfold e at *;linarith only [hp'])
  · intro x hx
    rw [hd,hn']
    have hh := hx.2
    unfold r at hh
    linarith only [hh,hx.1]
  intro x hx
  refine le_trans (exp_le_exp.mpr ?_) he''
  have ht' := hm (atRate_le hc n)
  have hg := hx.2.trans (mul_le_mul_of_nonneg_right hrl (by positivity))
  rw [hn',hd]
  linarith only [mul_le_mul_of_nonneg_left hl ha.le,
    mul_le_mul_of_nonneg_right hg hL,
    mul_le_mul_of_nonneg_right hbl (Nat.cast_nonneg (α := ℝ) n),ht']

theorem rigidity (W : Rules A M k) (hk : 3 ≤ k)
    {z y : ℝ} (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (h0 : 0 < p) (hp : p < survival y) (ht : 0 < t) (hε : 0 < ε) :
    ∃ c < density k y, ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, c*n ≤ (m:ℝ) →
      chance (game W V m) (fun X => ¬rigid W p t X) ≤ ε := by
  obtain ⟨a,u,ha,ha',hu,hu',hw⟩ := near_upper hk hz he hy hp
  obtain ⟨c,hc,hc'⟩ := exists_between ha'
  refine ⟨c,hc',?_⟩
  filter_upwards [rigid_tail W (by omega) ha.le hu hw h0 hu' ht
    (sub_pos.mpr hc) hε] with n hh
  intro V _ _ _ hn m hm
  have hle : atRate a n ≤ m := by
    exact_mod_cast (atRate_le ha.le n).trans
      ((mul_le_mul_of_nonneg_right hc.le (by positivity)).trans hm)
  have hl : (c-a)*n ≤ ((m-atRate a n:ℕ):ℝ) := by
    rw [Nat.cast_sub hle]
    linarith only [hm,atRate_le ha.le n]
  have hi := hh hn hl
  generalize heq : atRate a n + (m-atRate a n) = L at hi
  rw [Nat.add_sub_of_le hle] at heq
  exact heq.symm ▸ hi

theorem high_threshold (W : Rules A M k) (hk : 3 ≤ k)
    {y z : ℝ} (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (h0 : 0 < p) (hp : p < survival y) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c ∈ Set.Ioo (density k z) (density k y), ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, c*n ≤ (m:ℝ) → ∀ mode,
      chance (law W mode V m) (fun X => ¬rigid W p t X) ≤ δ := by
  let a := density k y
  have ha : 0 < a := density_pos (by omega) (hz.trans hy)
  obtain ⟨b,hb,hen⟩ := rigidity W hk hz he hy h0 hp ht (mul_pos (exp_pos (-(2*a*k^2))) hδ)
  have hz' := density_inc hk (show UpperBranch k z from ⟨hz,he.ge⟩) le_rfl hy.le hy
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hb hz')
  have hc1 := (le_max_right ..).trans_lt hc
  have hc0 := (density_pos (by omega : 0 < k) hz).trans hc1
  refine ⟨c,⟨hc1,hc'⟩,?_⟩
  filter_upwards [hen,large_enough k,(atRate_law hc0.le).lower ((le_max_left ..).trans_lt hc)]
    with n hn hl hu
  intro V _ _ _ hv m hm mode
  subst n
  have hle : atRate c (Fintype.card V) ≤ m := by exact_mod_cast (atRate_le hc0.le _).trans hm
  have hq : (atRate c (Fintype.card V):ℝ) ≤ a*Fintype.card V :=
    (atRate_le hc0.le _).trans (mul_le_mul_of_nonneg_right hc'.le (by positivity))
  exact (rigid_mono W mode V p t hle).trans (transfer W _ mode ha.le hl hq (hn rfl hu))

end
end UE.Partial

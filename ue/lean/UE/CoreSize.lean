module
public import UE.Orientation
public import UE.Degree
public import UE.Bracket

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Cycle
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


def touches (x : Table V m 3) (S : Finset V) (v : V) (i : Fin m) :=
  (∀ h, x i h ∈ S) ∧ ∃ h, x i h = v

/-- Two distinct internal rows through every vertex of a core subset. -/
def core (x : Table V m 3) (S : Finset V) :=
  ∀ v ∈ S, ∃ i j, i ≠ j ∧ touches x S v i ∧ touches x S v j

def score (x : Table V m 3) (S : Finset V) : ℝ :=
  (internalRows x S).card - (S.card:ℝ)

omit [Fintype V] in
theorem score_eq (x : Table V m 3) (S : Finset V) :
    score x S = grant (debit V 1) inside x S := by
  rw [grant_apply,debit,← internal_size,score]; ring

theorem score_le (x : Table V m 3) (S : Finset V) : score x S ≤ hall 1 x :=
  (score_eq x S).le.trans (to_peak _ S)

theorem score_top (x : Table V m 3) : score x (backbone x) = hall 1 x :=
  score_eq x _

theorem mem_backbone (x : Table V m 3) {S : Finset V} (hs : score x S = hall 1 x) :
    S ⊆ backbone x :=
  top_max (legal_debit.grant inside_gain x).1 ((score_eq x S).symm.trans hs).ge

theorem core_peak (x : Table V m 3) :
    ∃ S, core x S ∧ score x S = hall 1 x := by
  let T := univ.filter (fun S => score x S = hall 1 x)
  obtain ⟨S,hS,hmin⟩ := T.exists_min_image Finset.card
    ⟨backbone x, mem_filter.mpr ⟨mem_univ _,score_top x⟩⟩
  have he := (mem_filter.mp hS).2
  refine ⟨S,?_,he⟩
  intro v hv
  have hlt : score x (S.erase v) < score x S := by
    rw [he]
    exact lt_of_le_of_ne (score_le _ _) (fun hh => (card_erase_lt_of_mem hv).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_univ _,hh⟩)))
  have ht : internalRows x (S.erase v) ⊆ internalRows x S :=
    fun i hi => (internal_iff ..).mpr (((internal_iff ..).mp hi).trans (erase_subset _ _))
  have hd : 1 < (internalRows x S \ internalRows x (S.erase v)).card := by
    rw [card_sdiff_of_subset ht]
    have hc : (S.erase v).card + 1 = S.card := card_erase_add_one hv
    unfold score at hlt
    have hh : ((internalRows x (S.erase v)).card:ℝ) + S.card <
        (internalRows x S).card + ((S.erase v).card:ℝ) := by linarith
    rw [← Nat.cast_add,← Nat.cast_add] at hh
    have := Nat.cast_lt.mp hh
    omega
  have hd' (i) (hi : i ∈ internalRows x S \ internalRows x (S.erase v)) : touches x S v i := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
    have hp := (mem_filter.mp hu).2
    refine ⟨hp,?_⟩
    by_contra! h
    exact hn (mem_filter.mpr ⟨mem_univ _, fun j => mem_erase.mpr ⟨h j,hp j⟩⟩)
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hd
  exact ⟨i,j,hij,hd' i hi,hd' j hj⟩

def budget (x : Table V m 3) := ∑ v, (degree x v+1)^2

theorem internal_bound (x : Table V m 3) (S : Finset V) :
    ((internalRows x S).card:ℝ)^2 ≤ (S.card:ℝ) * budget x := by
  have ht : ((internalRows x S).card:ℝ) ≤ ∑ v ∈ S, (degree x v+1) := by
    rw [internal_size]
    refine le_trans ?_ (sum_le_sum (s := S) (fun v _ => le_add_of_nonneg_right
      (a := degree x v) zero_le_one))
    simp only [degree_sum,hist_cast]
    rw [sum_comm (s := S)]
    refine sum_le_sum fun i _ => ?_
    have hnn := fun v => sum_nonneg (s := univ) (fun j _ => mask_nn (x i j = v))
    rw [inside]
    split
    next h =>
      refine le_trans ?_ (single_le_sum (fun v _ => hnn v) (h 0))
      exact (keep (rfl : x i 0 = x i 0)).ge.trans
        (single_le_sum (fun j _ => mask_nn (x i j = x i 0)) (mem_univ 0))
    next => exact sum_nonneg fun v _ => hnn v
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun v => degree x v + 1)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans (hc.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by positivity)))


def slack := excessLimit 3 1 / 2
def mass := exp (-18)/4
def width := slack^2 / (25 / mass)

theorem slack_pos : 0 < slack := by
  obtain ⟨z,⟨hz,he,_,hb⟩,_⟩ := Statement.cubic
  have he' : truncMean z = 3 := he
  have hn := (excess_max (k:=3) le_rfl 1).1 0 (by simp)
  simp [price] at hn
  have hc : density 3 z < 1 := lt_trans hb (by norm_num)
  exact half_pos (lt_of_le_of_ne hn (fun h => hc.not_ge
    ((excess_zero_iff le_rfl hz (by simpa using he')).mp h.symm)))

theorem mass_pos : 0 < mass := by unfold mass; positivity
theorem width_pos : 0 < width := by
  have := slack_pos
  have := mass_pos
  unfold width
  positivity

def clean (x : Table V m 3) := ∀ i, Function.Injective (x i)
def large (x : Table V m 3) :=
  ∃ S, core x S ∧ score x S = hall 1 x ∧ width * m ≤ S.card

theorem large_of_budget (x : Table V m 3) (hm : 0 < m)
    (hs : slack*m ≤ hall 1 x) (hb : budget x ≤ (25/mass)*m) : large x := by
  obtain ⟨S,hc,he⟩ := core_peak x
  refine ⟨S,hc,he,?_⟩
  have hp := mass_pos
  have hq := slack_pos
  have hl : slack*m ≤ ((internalRows x S).card:ℝ) :=
    (hs.trans_eq he.symm).trans (sub_le_self _ (by positivity))
  have hi := ((pow_le_pow_left₀ (by positivity) hl 2).trans (internal_bound x S)).trans
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (25/mass)*m by positivity)
  convert hi using 1
  unfold width
  field_simp

theorem clean_chance (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (hv : Fintype.card V = n) (hn : 18 ≤ n) :
    4*mass ≤ chance (draw V 3 n) clean := by
  simp only [chance, clean, mask_all]
  rw [iid_mult _ (fun u => mask (Function.Injective u))]
  have hh := distinct_many V (k:=3) (m:=n) (a:=1)
    (by rw [hv]; norm_num;exact_mod_cast hn) (by rw [hv,one_mul])
  convert hh using 1
  norm_num [mass]
  ring
  rfl

/-- Uniform in the vertex type, including a complement of two marked vertices. -/
theorem residual_probability :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n →
      mass ≤ chance (draw V 3 n) (fun x => clean x ∧ large x) := by
  have hid : HasRate id 1 := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  have hp := mass_pos
  filter_upwards [excess_probability le_rfl zero_le_one hid slack_pos hp,
    eventually_ge_atTop 18] with n he hn
  intro V _ _ _ hv
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let bad (x : Table V n 3) := slack*n > hall 1 x
  let heavy (x : Table V n 3) := (25/mass)*n < budget x
  have h1 : chance (draw V 3 n) bad ≤ mass := by
    refine (chance_mono _ ?_).trans (he (uniformLaw V) (by rw [← hv];exact flat_unif))
    intro x hx
    have hu := (div_lt_iff₀ hpos).mpr (show hall 1 x < slack*n from hx)
    apply le_trans _ (neg_le_abs _)
    change slack ≤ -(hall 1 x / n - excessLimit 3 1)
    unfold slack at *
    linarith
  have h2 : chance (draw V 3 n) heavy ≤ mass := by
    refine (markov _ (f := budget) (fun x => sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity : 0 < (25/mass)*n) (fun _ hx => le_of_lt hx)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hh := (regular_light (V:=V) 3).budget zero_le_one (m:=n) (by rw [hv,one_mul])
    refine hh.trans ?_
    rw [hv]
    norm_num [sizeBudget]
    field_simp
    linarith
  have hi := clean_chance V hv hn
  have hb : chance (draw V 3 n) clean ≤
      chance (draw V 3 n) (fun x => clean x ∧ large x) +
      chance (draw V 3 n) (fun x => bad x ∨ heavy x) := by
    refine (chance_mono _ ?_).trans (chance_pair _ _ _)
    intro x hx
    by_cases h : bad x ∨ heavy x
    · exact Or.inr h
    exact Or.inl ⟨hx,large_of_budget x (by omega)
      (le_of_not_gt fun hh => h (.inl hh)) (le_of_not_gt fun hh => h (.inr hh))⟩
  linarith [(chance_pair (draw V 3 n) bad heavy).trans (add_le_add h1 h2)]

end Cycle


module
public import Incidence.SmallBox

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


/- Parallel edges are not identified a priori. The equality used in the
interval certificate follows from the fixed-point equations themselves. -/
variable {x : Point} {ε : ℝ}

def extend (s : Edge → Bool) (i : Edge) : Bool :=
  s i || (others i).all fun j => (incident j).any s

def spread (i : Edge) := extend (extend (extend (extend (fun j => j == i))))

theorem seed_reaches : ∀ i : Edge, 3 ≤ i.val → ∀ j, spread i j = true := by decide +kernel

theorem hit (hx : x ∈ Cube 15) (i j : Edge) (hj : j ∈ near i) :
    x j ≤ response w x i := by
  have hp := prod_le_prod_of_subset_of_le_one₀ (s:={j}) (t:=near i)
    (singleton_subset_iff.mpr hj) (f:=fun a => 1 - x a)
    (fun a _ => sub_nonneg.mpr (hx.2 a)) (fun a _ _ => sub_le_self _ (hx.1 a))
  rw [prod_singleton] at hp
  exact le_sub_comm.mpr hp

theorem advance_support (he : 0 < ε) (hx : x ∈ Cube 15) (h : T ε x = x)
    {s : Edge → Bool} (hs : ∀ j, s j = true → 0 < x j) :
    ∀ i, extend s i = true → 0 < x i := by
  intro i hi
  rcases Bool.or_eq_true_iff.mp hi with hi|hi
  · exact hs _ hi
  rw [← congrFun h i]
  apply mul_pos
  · unfold noise
    split <;> positivity
  apply prod_pos
  intro j hj
  have hm : j ∈ others i := by
    rwa [others,← List.mem_toFinset,erase_eq (bits_def _).1,(bits_def _).2.1]
  obtain ⟨l,hl,hl'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hi j hm)
  exact (hs l hl').trans_le (hit hx j l (by
    rwa [incident,← List.mem_toFinset,erase_eq (checks_def _).1,(checks_def _).2.1] at hl))

theorem leaf (h : T ε x = x) : x 0 = ε := by
  have h0 : vars 0 = ∅ := by decide +kernel
  rw [← congrFun h 0]
  change noise ε (v 0) * ∏ j ∈ vars 0, response w x j = ε
  rw [h0,prod_empty,mul_one,noise,ite_eq_right (by decide : v 0 ≠ 1)]

theorem positive_elsewhere (he : 0 < ε) (hx : x ∈ Cube 15) (h : T ε x = x)
    {i j : Edge} (hi : 0 < x i)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    0 < 1 - success ((near i).erase j) x := by
  by_cases hw : w i = 0
  · have hm : 0 ∈ (near i).erase j := by
      exact mem_erase.mpr ⟨Ne.symm hj0,mem_erase.mpr ⟨Ne.symm hi0,
        check_mem.mpr (by rw [hw]; rfl)⟩⟩
    have hu := prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hm)
      (f:=fun a => 1 - x a) (fun a _ => sub_nonneg.mpr (hx.2 a)) (fun a _ _ => sub_le_self _ (hx.1 a))
    rw [prod_singleton,leaf h] at hu
    exact sub_pos.mpr (hu.trans_lt (sub_lt_self _ he))
  have hi3 : 3 ≤ i.val := by
    by_contra! hlt
    exact hw (ite_eq_left hlt)
  have ha : ∀ l, (l == i) = true → 0 < x l := by simpa using hi
  have hu := advance_support he hx h (advance_support he hx h
    (advance_support he hx h (advance_support he hx h ha)))
  have hp (l) := hu l (seed_reaches i hi3 l)
  have nh : ∀ i j, ((near i).erase j).Nonempty := by decide +kernel
  obtain ⟨l,hl⟩ := nh i j
  have hb := prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hl)
    (f:=fun a => 1 - x a) (fun a _ => sub_nonneg.mpr (hx.2 a)) (fun a _ _ => sub_le_self _ (hx.1 a))
  rw [prod_singleton] at hb
  exact sub_pos.mpr (hb.trans_lt (sub_lt_self _ (hp _)))


theorem val_edge (h : T ε x = x) (i : Edge) :
    site v w (noise ε) x (v i) = x i * response w x i := by
  have hh : i ∈ variableSet v (v i) := by simp [variableSet]
  have hu : x i = noise ε (v i) * ∏ j ∈ vars i, response w x j := (congrFun h i).symm
  rw [site,← prod_erase_mul _ _ hh,← mul_assoc,← hu]

theorem same_check {i j : Edge} (hs : w i = w j) (hn : i ≠ j) (x : Point) :
    response w x i = 1 - (1 - x j) * success ((near i).erase j) x ∧
    response w x j = 1 - (1 - x i) * success ((near i).erase j) x := by
  have hj : j ∈ near i := mem_erase.mpr ⟨hn.symm,check_mem.mpr (by rw [hs])⟩
  have hi : i ∈ near j := mem_erase.mpr ⟨hn,check_mem.mpr (by rw [hs])⟩
  have he : (near i).erase j = (near j).erase i := by
    unfold near
    rw [hs,erase_right_comm]
  constructor
  · rw [response,success,success,mul_prod_erase _ (fun j => 1 - x j) hj]
  rw [he,response,success,success,mul_prod_erase _ (fun j => 1 - x j) hi]

theorem difference (h : T ε x = x) {i j : Edge} (hs : w i = w j) (hn : i ≠ j) :
    site v w (noise ε) x (v i) - site v w (noise ε) x (v j) =
    (x i - x j) * (1 - success ((near i).erase j) x) := by
  obtain ⟨hu,hz⟩ := same_check hs hn x
  rw [val_edge h,val_edge h,hu,hz]
  ring

theorem reverse_site (hx : x ∈ Cube 15) (h : T ε x = x) {i j : Edge} (hs : w i = w j)
    (hlt : site v w (noise ε) x (v i) < site v w (noise ε) x (v j)) :
    response w x j ≤ response w x i := by
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  have hg := sub_neg.mpr hlt
  rw [difference h hs hn] at hg
  have hc := success_mem ((near i).erase j) hx
  have hu : x i ≤ x j := by
    by_contra! hgt
    exact (not_lt.mpr (mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hc.2))) hg
  obtain ⟨hi,hj⟩ := same_check hs hn x
  rw [hj,hi]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left hu _) hc.1) _

end Codes.BEC.AR4JA

module
public import Incidence.RoundedStep

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


/-- Both terms use denominator Q^7. For the check term we count zero or one
erasure and move the constant three to the other side of the comparison. -/
def siteQ (e : ℕ) (y : V) (a : Fin 5) :=
  output e a * product (bits a) y * Q^(6 - (bits a).length)
def single (I : List Edge) (x : V) (i : Edge) := x i * product (I.erase i) (comp x)
def goodQ (x : V) (r : Fin 3) :=
  let I := checks r
  (product I (comp x) + (I.map (single I x)).sum) * Q^(7 - I.length)

def totalQ (e : ℕ) (up : Bool) (x z : V) : ℕ :=
  ((List.finRange 5).map (siteQ e (checkQ up x))).sum +
  ((List.finRange 3).map (goodQ z)).sum

def siteReal (e : ℕ) (y : Point) (a : Fin 5) :=
  noise (readQ e) a * ∏ j ∈ variableSet v a, y j

theorem denom_cancel {k : ℕ} (a : ℕ) (hk : k ≤ 7) :
    ((a * Q^(7-k) : ℕ) : ℝ) / (Q:ℝ)^7 = (a:ℝ) / (Q:ℝ)^k := by
  rw [Nat.cast_mul,Nat.cast_pow]
  apply (div_eq_div_iff (pow_pos denom 7).ne' (pow_pos denom k).ne').mpr
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hk]

theorem site_eval (e : ℕ) (y : V) (a) :
    (siteQ e y a : ℝ) / (Q:ℝ)^7 = siteReal e (point y) a := by
  obtain ⟨hl,he,hk⟩ := bits_def a
  rw [siteQ,show 6 - (bits a).length = 7 - ((bits a).length + 1) by omega,
    denom_cancel _ (by omega),Nat.cast_mul,pow_succ',← div_mul_div_comm,
    product_read hl,he,siteReal,← output_read]
  rfl

theorem single_eval {I : List Edge} (hl : I.Nodup) {x : V} (hx : Valid x) {i : Edge}
    (hi : i ∈ I) :
    (single I x i : ℝ) / (Q:ℝ)^I.length =
      point x i * success (I.toFinset.erase i) (point x) := by
  have he : I.length = (I.erase i).length + 1 := by
    rw [List.length_erase_of_mem hi]
    have := List.length_pos_of_mem hi
    omega
  rw [single,Nat.cast_mul,he,pow_succ',← div_mul_div_comm,read_success (hl.erase i) hx,erase_eq hl]
  rfl

theorem good_eval {x} (hx : Valid x) (r) :
    (goodQ x r : ℝ) / (Q:ℝ)^7 = 1 - multiple (atCheck w r) (point x) := by
  obtain ⟨hl,he,hk⟩ := checks_def r
  unfold goodQ
  dsimp only
  rw [denom_cancel _ hk,Nat.cast_add,add_div,read_success hl hx,
    ← List.sum_toFinset _ hl,Nat.cast_sum,Finset.sum_div,multiple,← he]
  have hs : ∑ i ∈ (checks r).toFinset, (single (checks r) x i : ℝ) / (Q:ℝ)^(checks r).length =
      ∑ i ∈ (checks r).toFinset, point x i * success ((checks r).toFinset.erase i) (point x) :=
    sum_congr rfl fun _ hi => single_eval hl hx (List.mem_toFinset.mp hi)
  rw [hs]
  ring

theorem raw_sum {n : ℕ} (f : Fin n → ℕ) :
    ((((List.finRange n).map f).sum : ℕ) : ℝ) / (Q:ℝ)^7 = ∑ i, (f i:ℝ) / (Q:ℝ)^7 := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n),Nat.cast_sum,Finset.sum_div]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem total_read {z : V} (hz : Valid z) (e b x) :
    (totalQ e b x z : ℝ) / (Q:ℝ)^7 =
    (∑ a, siteReal e (point (checkQ b x)) a) + 3 - ∑ r, multiple (atCheck w r) (point z) := by
  rw [totalQ,Nat.cast_add,add_div,raw_sum,raw_sum]
  simp only [site_eval,good_eval hz,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,← add_sub_assoc]

theorem sites_mono {e : ℕ} (he : e ≤ Q) {z y : Point} (hz : z ∈ Cube 15) (hle : z ≤ y) :
    ∑ a, siteReal e z a ≤ ∑ a, siteReal e y a := sum_le_sum fun _ _ =>
  mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => hz.1 j) (fun j _ => hle j))
    ((noise_mem (read_mem he)).1 _)


theorem totals {e : ℕ} (he : e ≤ Q) {l r : V} (hl : Valid l) (hr : Valid r)
    {x : Point} (lo : point l ≤ x) (hi : x ≤ point r) :
    (totalQ e false l r : ℝ) / (Q:ℝ)^7 ≤ 3 + G (readQ e) x ∧
    3 + G (readQ e) x ≤ (totalQ e true r l : ℝ) / (Q:ℝ)^7 := by
  have hx : x ∈ Cube 15 := ⟨(point_mem hl).1.trans lo,hi.trans (point_mem hr).2⟩
  have A := sites_mono he (point_mem (check_valid false l))
    ((check_box hl).1.trans (response_le w hx lo))
  have B := sites_mono he (response_mem w hx)
    ((response_le w (point_mem hr) hi).trans (check_box hr).2)
  rw [total_read hr,total_read hl]
  change _ ≤ 3 + ((∑ a, siteReal e (response w x) a) - ∑ r', multiple (atCheck w r') x) ∧ _
  rw [add_sub_assoc] -- collect the right-hand check penalties
  unfold G value site
  unfold siteReal at *
  have C : ∑ r', multiple (atCheck w r') x ≤ ∑ r', multiple (atCheck w r') (point r) :=
    sum_le_sum fun _ _ => multiple_le _ hx (point_mem hr) hi
  have D : ∑ r', multiple (atCheck w r') (point l) ≤ ∑ r', multiple (atCheck w r') x :=
    sum_le_sum fun _ _ => multiple_le _ (point_mem hl) hx lo
  constructor <;> linarith

theorem bad_box {e : ℕ} (he : e ≤ Q) {l r : V} (hl : Valid l) (hr : Valid r)
    {x : Point} (lo : point l ≤ x) (hi : x ≤ point r)
    (h : totalQ e true r l ≤ 3 * Q^7) : G (readQ e) x ≤ 0 := by
  have t := (totals he hl hr lo hi).2
  have h' : (totalQ e true r l : ℝ) / (Q:ℝ)^7 ≤ 3 :=
    (div_le_iff₀ (pow_pos denom 7)).mpr (by exact_mod_cast h)
  exact (add_le_iff_nonpos_right 3).mp (t.trans h')

theorem good_box {e : ℕ} (he : e ≤ Q) {l r : V} (hl : Valid l) (hr : Valid r)
    {x : Point} (lo : point l ≤ x) (hi : x ≤ point r)
    (h : 3 * Q^7 < totalQ e false l r) : 0 < G (readQ e) x := by
  have t := (totals he hl hr lo hi).1
  have h' : 3 < (totalQ e false l r : ℝ) / (Q:ℝ)^7 :=
    (lt_div_iff₀ (pow_pos denom 7)).mpr (by exact_mod_cast h)
  exact (lt_add_iff_pos_right 3).mp (h'.trans_le t)
end Codes.BEC.AR4JA

module
public import UE.Palette

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


namespace Market
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (d : Market k)

omit [Fintype V] in
theorem initial_pick (x : Table V m k) (e : Fin m) : (d.chosen x 0 e).val = 0 := by
  have hh := d.pick_first (d.bid x 0 ∘ x e) ⟨0,d.hk⟩ (fun _ => le_rfl)
  exact Nat.eq_zero_of_le_zero hh

theorem clip_votes (q : ℝ) (hq : 0 ≤ q) (j : ℕ) (hj : d.limitVote ≤ j) :
    clipPrice (q + d.γ*(j - d.b)) = 1 := by
  have hh : 1/d.γ+d.b ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hj)
  have he : 1 ≤ q+d.γ*(j-d.b) := by
    linarith only [hq,(div_le_iff₀ d.hg).mp (le_sub_iff_add_le.mpr hh)]
  simp [clipPrice,min_eq_right he]

abbrev BoundedRecord := Fin d.T → Fin (d.limitVote+1) × Bool

def recoverPrice (C : d.BoundedRecord) : ℕ → ℝ
  | 0 => 0
  | t+1 =>
      if ht : t < d.T then
        clipPrice (recoverPrice C t + d.γ*((C ⟨t,ht⟩).1.val - d.b))
      else 0

def compress (x : Table V m k) (i : Link m k) : d.BoundedRecord := fun t =>
  let j := hist (d.target x (d.bid x t)) (flat x i)
  (⟨min j d.limitVote,Nat.lt_succ_of_le (min_le_right _ _)⟩,decide (d.chosen x t i.1 = i.2))

omit [Fintype V] in
theorem recover_price (x : Table V m k) (i : Link m k) {t : ℕ} (ht : t ≤ d.T) :
    d.recoverPrice (d.compress x i) t = d.bid x t (flat x i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [recoverPrice,dite_eq_left (show t < d.T from ht),ih (by omega),bid_succ]
    let j := hist (d.target x (d.bid x t)) (flat x i)
    let q := d.bid x t (flat x i)
    change clipPrice (q + d.γ*((min j d.limitVote:ℕ)-d.b)) =
      clipPrice (q + d.γ*(j-d.b))
    rcases le_total j d.limitVote with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,d.clip_votes _ (d.bid_mem x _ _).1 _ le_rfl,
      d.clip_votes _ (d.bid_mem x _ _).1 _ h]

omit [Fintype V] in
theorem preserves (x : Table V m k) (i : Link m k) (t : Fin d.T) :
    ((d.record x i t).1.val,(d.record x i t).2) =
      (d.recoverPrice (d.compress x i) t,(d.compress x i t).2) := by
  rw [recover_price d x i t.isLt.le]
  rfl

theorem alphabet_bound :
    Fintype.card d.BoundedRecord ≤ (2*(⌈1/d.γ⌉₊+2))^d.T := by
  have hd : d.limitVote ≤ ⌈1/d.γ⌉₊+1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.le_ceil _) d.hb.2
  unfold BoundedRecord
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _

/-- A common finite set contains every record for fixed parameters,
independently of the number of variables and the row degrees. -/
theorem record_bound : ∃ T : Finset (Fin d.T → ℝ × Bool),
    T.card ≤ (2*(⌈1/d.γ⌉₊+2))^d.T ∧
    ∀ {V : Type} [DecidableEq V] {m : ℕ} (x : Table V m k) (i : Link m k),
      (fun t => ((d.record x i t).1.val,(d.record x i t).2)) ∈ T := by
  refine ⟨univ.image (fun C : d.BoundedRecord => fun t : Fin d.T =>
    (d.recoverPrice C t,(C t).2)),card_image_le.trans (card_univ.le.trans d.alphabet_bound),?_⟩
  intro V _ m x i
  exact mem_image.mpr ⟨d.compress x i, mem_univ _, funext fun t => (d.preserves x i t).symm⟩

theorem bounded_cut (x : Table V m k) :
    hall d.b x ≤ d.bill x ∧
    ∃ t < d.T, ∃ r ∈ Set.Ioc (0:ℝ) 1,
      d.bill x ≤ balance x d.b (level (d.bid x t) r) +
        ((Fintype.card V:ℝ)/(2*d.γ*d.T) + d.γ/2*(∑ v, (degree x v+1)^2)) := by
  have hx : d.regret x = (Fintype.card V:ℝ)/(2*d.γ*d.T) + d.γ/2*(∑ v, (degree x v+1)^2) := by
    have := d.hg
    have := d.hT
    unfold regret
    field_simp
  rw [← hx]
  obtain ⟨t,ht,r,hr,hu⟩ := d.cut x
  refine ⟨d.hall_le_bill x,?_⟩
  rcases le_or_gt r 1 with h|h
  · exact ⟨t,ht,r,⟨hr,h⟩,hu⟩
  refine ⟨0,d.hT,1,⟨zero_lt_one,le_rfl⟩,?_⟩
  have hd : level (d.bid x t) r = level (d.bid x 0) 1 := by
    ext v
    rw [level_mem,level_mem]
    have hh := d.bid_mem x t v
    simp [bid,not_le_of_gt (hh.2.trans_lt h)]
  rwa [hd] at hu

end Market


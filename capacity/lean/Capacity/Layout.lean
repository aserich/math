module

public import Capacity.Row

/-! Regular punctured degrees. A batch has kᵢ punctures, d kᵢ visible bits
and d kᵢ parity checks for each sender i. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

structure Layout (ι : Type) where
  d : ℕ
  hd : 0 < d
  k : ι → ℕ
  hk : ∀ i, 0 < k i

abbrev Messages (ι : Type) := ι → PairList
abbrev Tag (ι : Type) := ι × Bool

namespace Layout
variable {ι : Type} (P : Layout ι)

def n (i : ι) := P.k i * P.d
abbrev D := 16 * P.d
theorem d_ge : 16 ≤ P.D := by
  exact Nat.le_mul_of_pos_right _ P.hd

theorem n_pos (i : ι) : 0 < P.n i := Nat.mul_pos (P.hk i) P.hd

instance nk (i : ι) : NeZero (P.k i) := ⟨(P.hk i).ne'⟩
instance nn (i : ι) : NeZero (P.n i) := ⟨(P.n_pos i).ne'⟩
instance nd : NeZero P.D := ⟨(Nat.mul_pos (by decide : 0 < 16) P.hd).ne'⟩

abbrev Coord := Σ i : ι, Fin (P.n i)
abbrev Punct := Σ i : ι, Fin (P.k i)
abbrev Visible := P.Coord → B₂
abbrev VPort := P.Coord × Fin 16
abbrev Label (i : ι) := Fin (P.n i) × Fin 16
abbrev Inner := Fin P.D
abbrev Wire := P.Coord × Port

def read (j : P.VPort) (u : P.Visible) := u j.1
def feedV (x : Messages ι) (j : P.VPort) := x j.1.1 true
def feedP (x : Messages ι) (j : P.Punct) (_ : P.Inner) := x j.1 false
def socket (i : ι) (a : P.Label i) : P.VPort := (⟨i,a.1⟩,a.2)
def rowSocket (i : ι) (q : Bool) (a : P.Label i) : P.Wire := (⟨i,a.1⟩,q,a.2)
def tag (j : P.Wire) : Tag ι := (j.1.1,j.2.1)

theorem sockets (i : ι) : P.k i * P.D = P.n i * 16 := by
  unfold D n
  ring

theorem card_label (i : ι) : Fintype.card (P.Label i) = P.n i * 16 := by
  simp [Label]

theorem uniform_label (i : ι) (f : P.Label i → ℝ) :
    16*(P.n i:ℝ)*(FD.unif (P.Label i)).E f = ∑ a, f a := by
  rw [FD.unif_E,card_label,Nat.cast_mul,Nat.cast_ofNat,mul_comm 16,
    mul_div_cancel₀ _ (by have := P.n_pos i; positivity)]

variable [Fintype ι]

theorem card_coord : Fintype.card P.Coord = ∑ i,P.n i := by
  simp [Coord,Fintype.card_sigma]

theorem card_punct : Fintype.card P.Punct = ∑ i,P.k i := by
  simp [Punct,Fintype.card_sigma]

theorem sum_coord (f : P.Coord → ℝ) :
    ∑ j,f j = ∑ i,∑ a : Fin (P.n i),f ⟨i,a⟩ := Fintype.sum_sigma _

theorem sum_ports (f : P.VPort → ℝ) :
    ∑ j,f j = ∑ i,∑ a : P.Label i,f (P.socket i a) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  exact Fintype.sum_congr _ _ fun i ↦ (Fintype.sum_prod_type (fun a : P.Label i ↦ f (P.socket i a))).symm

theorem sum_weighted (f : P.Coord → ℝ) :
    ∑ j : P.VPort,f j.1 = 16*∑ j,f j := by
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum]

noncomputable def C : ℝ := ∑ i,32*(P.n i:ℝ)
noncomputable def H₀ : ℝ := ∑ i,((P.n i:ℝ)+(P.k i:ℝ))

theorem C_pos [Nonempty ι] : 0 < P.C := by
  exact sum_pos (fun i _ ↦ mul_pos (by norm_num) (Nat.cast_pos.mpr (P.n_pos i))) univ_nonempty

variable [DecidableEq ι]

abbrev prior : FD P.Visible := Ch.truth P.Coord

theorem prior_E (f : P.Visible → ℝ) :
    P.prior.E f = (∑ u, f u)/Fintype.card P.Visible := by
  have he : P.prior = FD.unif P.Visible := FD.unif_pi (A:=fun _ : P.Coord ↦ B₂)
  rw [he,FD.unif_E]

theorem prior_coord (j : P.Coord) : P.prior.map (fun u ↦ u j) = fair :=
  FD.pi_marginal _ _

theorem prior_fair (j : P.VPort) : P.prior.map (P.read j) = fair := P.prior_coord j.1

theorem prior_ent : P.prior.ent = ∑ i,(P.n i:ℝ) := by
  rw [prior,Ch.truth,FD.ent_pi]
  simp [fair,FD.ent_fair,P.card_coord]

/-- Channel use with the preceding or complementary users supplied. -/
abbrev Other (S : Finset ι) := { j : P.Coord // j.1 ∉ S }
def other (S : Finset ι) (u : P.Visible) (j : P.Other S) := u j

def I (Q : Ch P.Visible) (S : Finset ι) : ℝ := Q.gain P.prior (Ch.see (P.other S))
def slack (Q : Ch P.Visible) (S : Finset ι) : ℝ := P.I Q S - ∑ i ∈ S,(P.k i:ℝ)
def Meets (Q : Ch P.Visible) (δ : ℝ) : Prop :=
  ∀ S : Finset ι, S ≠ ∅ → δ ≤ P.slack Q S

theorem sum_other (S : Finset ι) (f : P.Coord → ℝ) :
    (∑ j : P.Other S, f j) = ∑ i,if i ∈ S then 0 else ∑ a : Fin (P.n i),f ⟨i,a⟩ := by
  rw [← sum_subtype (univ.filter (fun j : P.Coord ↦ j.1 ∉ S)) (by simp) f,sum_filter,
    sum_coord]
  exact Fintype.sum_congr _ _ fun i ↦ by by_cases h : i ∈ S <;> simp [h]

theorem prior_other_ent (S : Finset ι) :
    (P.prior.map (P.other S)).ent = ∑ i,if i ∈ S then 0 else (P.n i:ℝ) := by
  change ((FD.pi fun _ : P.Coord ↦ fair).map (fun u (j : P.Other S) ↦ u j)).ent = _
  rw [FD.pi_restrict _ (fun j : P.Coord ↦ j.1 ∉ S),FD.ent_pi]
  simp_rw [fair, FD.ent_fair]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using!
    P.sum_other S (fun _ ↦ 1)

end Layout
end
end Capacity


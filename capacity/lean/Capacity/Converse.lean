module

public import Capacity.Fano

/-! The converse allows every deterministic separate encoder and every
joint decoder. The time-sharing design depends only on the encoders. -/
@[expose] public section
namespace Capacity
open Filter Finset
noncomputable section

namespace MAC
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {X : ι → Type} [∀ i,Fintype (X i)] {m : ι → ℕ}

def realized [Nonempty J] (E : Encoder X J m) : Design X where
  J := J
  law := FD.unif J
  use := fun j i ↦ ((bitsLaw m i).map (E i)).map fun v ↦ v j

theorem single_letter [Nonempty J] (E : Encoder X J m) (W : Ch (Input X)) (S : Finset ι) :
    cut (through m W E) (bitsLaw m) S ≤ (Fintype.card J:ℝ)*(realized E).rate W S := by
  let p := fun i ↦ (bitsLaw m i).map (E i)
  have he : cut (through m W E) (bitsLaw m) S = cut (block W J) p S :=
    cut_map (block W J) S (bitsLaw m) E
  rw [he]
  refine (cut_many W p S).trans_eq ?_
  unfold Design.rate realized
  dsimp only
  rw [FD.unif_E,mul_div_cancel₀ _ (by positivity)]

theorem finite_converse [Nonempty J] (E : Encoder X J m) (W : Ch (Input X))
    (read : (J → W.Y) → Net.Payload m) (S : Finset ι) :
    (∑ i ∈ S,(m i:ℝ)) ≤ Fintype.card J*(realized E).rate W S +
      (1+error W E read * ∑ i,(m i:ℝ)) :=
  (bits_fano m W E read S).trans (add_le_add_left (single_letter E W S) _)

def achieved (n : ℕ) (m : ι → ℕ) (i : ι) : ℝ := (m i:ℝ)/n

theorem finite_rate [Nonempty J] (E : Encoder X J m) (W : Ch (Input X))
    (read : (J → W.Y) → Net.Payload m) (S : Finset ι) :
    total (achieved (Fintype.card J) m) S ≤ (realized E).rate W S +
      (1/(Fintype.card J:ℝ)+error W E read * total (achieved (Fintype.card J) m) univ) := by
  have hn : 0 < (Fintype.card J:ℝ) := by positivity
  unfold total achieved
  rw [← sum_div,← sum_div,← mul_div_assoc,← add_div,div_le_iff₀ hn,
    add_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [finite_converse E W read S]

abbrev Class (X : ι → Type) := Ch (Input X) → Prop

/-- Closure of the ordinary union over finite time sharing. -/
def Shannon (F : Class X) (R : ι → ℝ) :=
  (∀ i,0 ≤ R i) ∧ ∀ ε : ℝ,0 < ε → ∃ D : Design X,
    ∀ W,F W → ∀ S : Finset ι,total R S ≤ D.rate W S + ε

structure Transmission {ι : Type} (X : ι → Type) where
  T : Type
  [ft : Fintype T]
  [dt : DecidableEq T]
  [nt : Nonempty T]
  bits : ι → ℕ
  send : Encoder X T bits

attribute [instance] Transmission.ft Transmission.dt Transmission.nt

namespace Transmission
variable (A : Transmission X)
def size := Fintype.card A.T
def rate := achieved A.size A.bits
def Near (F : Class X) (R : ι → ℝ) (ε : ℝ) :=
  1/(A.size:ℝ) ≤ ε ∧ (∀ i, |A.rate i - R i| ≤ ε) ∧
  ∀ W,F W → ∃ read,error W A.send read ≤ ε
end Transmission

def Operational (F : Class X) (R : ι → ℝ) :=
  (∀ i,0 ≤ R i) ∧ ∀ ε : ℝ,0 < ε → ∃ A : Transmission X, A.Near F R ε

variable {F : Class X} {R : ι → ℝ}

theorem converse (h : Operational F R) : Shannon F R := by
  refine ⟨h.1,fun ε he ↦ ?_⟩
  let c := (Fintype.card ι:ℝ)+1+∑ i,(R i+1)
  have hc : 0 < c := by
    have hu : 0 ≤ ∑ i,(R i+1) := sum_nonneg fun i _ ↦ add_nonneg (h.1 i) zero_le_one
    unfold c
    positivity
  let δ := min 1 (ε/c)
  have hd : 0 < δ := lt_min one_pos (div_pos he hc)
  have hde : δ*c ≤ ε := (le_div_iff₀ hc).mp (min_le_right _ _)
  obtain ⟨A,hn,hr,hw⟩ := h.2 δ hd
  refine ⟨realized A.send,fun W hW S ↦ ?_⟩
  obtain ⟨read,hb⟩ := hw W hW
  have hm := finite_rate A.send W read S
  have ht : total R S ≤ total A.rate S + Fintype.card ι*δ := by
    have hh := sum_le_sum (s:=S) (fun i _ ↦
      show R i ≤ A.rate i+δ by linarith only [(abs_le.mp (hr i)).1])
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
    exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_univ S)) hd.le) _)
  have hg : total A.rate univ ≤ ∑ i,(R i+1) := by
    apply sum_le_sum
    intro i _
    linarith only [(abs_le.mp (hr i)).2,show δ ≤ 1 from min_le_left _ _]
  have np : 0 ≤ total A.rate univ := sum_nonneg fun _ _ ↦ div_nonneg (by positivity) (by positivity)
  have hu := mul_le_mul hb hg np hd.le
  change total A.rate S ≤ _ + (1/(A.size:ℝ) + error W A.send read * total A.rate univ) at hm
  unfold c at hde
  linarith only [hde,ht,hn,hm,hu]

end MAC
end
end Capacity


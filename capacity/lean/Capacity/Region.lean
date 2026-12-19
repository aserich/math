module

public import Capacity.Backoff
public import Capacity.Sparse
public import Capacity.LearnSpeed

/-! The exact operational region with fixed parity degrees, separate
encoders and a joint finite-precision sum-product decoder. -/
@[expose] public section
namespace Capacity
open Filter Finset
noncomputable section

namespace MAC

structure Coupled {ι : Type} [Fintype ι] (X : ι → Type) where
  A : Family X
  V : ι → ℝ
  s : ℕ
  C : A.Book V s

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]
  {R : ι → ℝ} {F : Class X}

namespace Coupled
variable (D : Coupled X)
def tx : Transmission X where
  T := D.A.Time D.s
  bits := D.A.bits D.V D.s
  send := D.A.encode D.V D.s D.C

def size := D.A.uses D.s
def rate := D.A.rate D.V D.s
def read (W : Ch (Input X)) := D.A.read D.V D.s D.C W
def failure (W : Ch (Input X)) := error W D.tx.send (D.read W)

omit [DecidableEq ι] [∀ i,Fintype (X i)] in
theorem tx_size : D.tx.size = D.size := D.A.card_time D.s

omit [DecidableEq ι] [∀ i,Fintype (X i)] in
theorem tx_rate : D.tx.rate = D.rate := by
  rw [Transmission.rate,D.tx_size]
  rfl

/-- All parameters are finite. The cutoff k applies to the circuit
bound only. Reliability covers all finite output alphabets at once. -/
structure Certified (F : Class X) (R : ι → ℝ) (d k p : ℕ) (ε : ℝ) : Prop where
  degree : D.A.U.P.d = d
  sparse : (D.A.edges D.s:ℝ) ≤ D.size*density R d
  depth : 2^(2^D.A.rounds D.s) ≤ D.size
  long : k ≤ D.size
  step : 1/(D.size:ℝ) ≤ ε
  rates : ∀ i, |D.rate i - R i| ≤ ε
  reliable : ∀ W, F W → (D.size:ℝ)^p*D.failure W ≤ ε
  receivers : ∀ (Y : Type) [Fintype Y],Fintype.card Y ≤ k →
    D.A.readCost D.V D.s Y ^ (p+1) ≤ D.size^(p+2)
  senders : ∀ i,D.A.writeCost D.V D.s i ≤ D.size^3

variable {D} {d k p : ℕ} {ε : ℝ}
theorem Certified.near (h : D.Certified F R d k 0 ε) : D.tx.Near F R ε := by
  rw [Transmission.Near,D.tx_size,D.tx_rate]
  refine ⟨h.step,h.rates,fun W hW ↦ ⟨D.read W,?_⟩⟩
  simpa only [failure,pow_zero,one_mul] using h.reliable W hW

theorem Certified.decoder (h : D.Certified F R d k p ε) (W : Ch (Input X))
    (hk : Fintype.card W.Y ≤ k) :
    ∃ c : ℕ,c^(p+1) ≤ D.size^(p+2) ∧ Gates (symbols D.tx.T W.Y) c (bitsOut (D.read W)) :=
  ⟨_,h.receivers W.Y hk,D.A.circuit D.V D.s D.C W⟩

theorem Certified.encoder (h : D.Certified F R d k p ε) (i : ι) :
    Gates (payloadWires (D.tx.bits i)) (D.size^3)
      (Set.range fun z : D.tx.T × X i ↦
        fun x ↦ truthBit (D.tx.send i x z.1 = z.2)) :=
  (D.A.write_circuit D.V D.s D.C i).more (h.senders i)

variable (D) (Y : Type) [Fintype Y] [Nonempty Y]
def trained : Transmission X where
  T := D.A.Entire D.V D.s Y
  bits := D.A.bits D.V D.s
  send := D.A.write D.V D.s Y D.C

def learn := D.A.learn D.V D.s Y D.C

/-- The extra prefix and the joint decoder are both fixed before
specifying any transition probabilities on the designated alphabet. -/
structure Both (F : Class X) (R : ι → ℝ) (d k p : ℕ) (ε : ℝ) : Prop where
  supplied : D.Certified F R d k p ε
  overhead : D.A.overhead D.V Y D.s ^ (p+1) ≤ D.size
  rates : ∀ i,|(D.trained Y).rate i - R i| ≤ ε
  reliable : ∀ w : Table X Y,F (Ch.table w) →
    ((D.trained Y).size:ℝ)^p*error (Ch.table w) (D.trained Y).send (D.learn Y) ≤ ε
  cost : D.A.learnCost D.V D.s Y ^ (p+1) ≤ (D.trained Y).size^(p+2)

variable {D Y}
theorem Both.decoder (h : D.Both Y F R d k p ε) :
    ∃ c : ℕ,c^(p+1) ≤ (D.trained Y).size^(p+2) ∧
      Gates (symbols (D.trained Y).T Y) c (bitsOut (D.learn Y)) :=
  ⟨_,h.cost,D.A.learned_circuit D.V D.s Y D.C⟩

theorem Both.encoder (h : D.Both Y F R d k p ε) (i : ι) :
    Gates (payloadWires ((D.trained Y).bits i)) (D.size^3)
      (Set.range fun z : (D.trained Y).T × X i ↦
        fun x ↦ truthBit ((D.trained Y).send i x z.1 = z.2)) :=
  (D.A.pilot_encoder D.V D.s Y D.C i).more (h.supplied.senders i)

end Coupled

def Universal (F : Class X) (R : ι → ℝ) :=
  (∀ i,0 ≤ R i) ∧ ∃ d : ℕ,∀ (Y : Type) [Fintype Y] [Nonempty Y],
    ∀ k p : ℕ,∀ ε : ℝ,0 < ε → ∃ D : Coupled X,D.Both Y F R d k p ε

def BPregion (F : Class X) (R : ι → ℝ) :=
  (∀ i,0 ≤ R i) ∧ ∃ d : ℕ,∀ k p : ℕ,∀ ε : ℝ,0 < ε →
    ∃ D : Coupled X,D.Certified F R d k p ε

theorem BPregion.operational (h : BPregion F R) : Operational F R := by
  obtain ⟨hn,d,hd⟩ := h
  refine ⟨hn,fun ε he ↦ ?_⟩
  obtain ⟨D,hD⟩ := hd 0 0 ε he
  exact ⟨D.tx,hD.near⟩

variable [Nonempty ι]
theorem universal (h : Shannon F R) : Universal F R := by
  obtain ⟨d,hd,hg⟩ := fixed_degree (X:=X) R
  refine ⟨h.1,2*d,fun Y _ _ k p ε he ↦ ?_⟩
  have he' : 0 < ε/2 := by positivity
  obtain ⟨V,hV,D,ρ,hρ,hi⟩ := shrink h he'
  obtain ⟨A,ha,ht,hs⟩ := family D V hρ (2*d) (by omega) (hV.degree hg)
  have hn := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp A.grows) (a:=(1:ℝ))
  have hr : ∀ᶠ s in atTop, ∀ i,|(A.bits V s i:ℝ)/A.symbolsSent V s Y-V i| < ε/2 := by
    refine eventually_all.mpr fun i ↦ ?_
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (A.pilot_rates V Y hV.nn i) _ he')
  obtain ⟨s,hk,h1,h2,h3,h4,h5,h6,h7,h8⟩ :=
    ((A.grows.eventually (eventually_ge_atTop k)).and
      ((hn.eventually_le_const he').and
      (((A.rapid p).eventually_le_const he).and
      ((A.read_power V k (p+1)).and ((A.write_power V).and
      ((A.dominates ((A.overhead_poly V Y).pow (p+1))).and
      (hr.and (((A.learn_rapid V Y p).eventually_le_const he).and
      (A.learn_power V Y (p+1)))))))))).exists
  obtain ⟨C,hC,hL⟩ := A.simultaneous hV.nn hs s
  change 1/(A.uses s:ℝ) ≤ ε/2 at h1
  refine ⟨⟨A,V,s,C⟩,⟨ha,?_,A.rounds_bound s,hk,h1.trans (by linarith),?_,?_,h3,h4⟩,
    h5,?_,?_,h8⟩
  · rw [← ha]
    exact A.total_edges R ht hV.high s
  · intro i
    change |A.rate V s i-R i| ≤ ε
    have hu := A.rate_range hV.nn s i
    exact abs_le.mpr ⟨by linarith only [hu.1,hV.low i,h1],by linarith only [hu.2,hV.le i,he]⟩
  · intro W hW
    exact (mul_le_mul_of_nonneg_left (hC W (hi W hW))
      (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (A.uses s)) p)).trans h2
  · intro i
    change |(A.bits V s i:ℝ)/A.symbolsSent V s Y - R i| ≤ ε
    have hu := abs_lt.mp (h6 i)
    exact abs_le.mpr ⟨by linarith only [hu.1,hV.low i],by linarith only [hu.2,hV.le i,he]⟩
  intro w hw
  exact (mul_le_mul_of_nonneg_left (hL Y w (hi _ hw))
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (A.symbolsSent V s Y)) p)).trans h7

omit [Nonempty ι] in
theorem Universal.basic (h : Universal F R) : BPregion F R := by
  obtain ⟨hn,d,hd⟩ := h
  refine ⟨hn,d,fun k p ε he ↦ ?_⟩
  obtain ⟨D,hD⟩ := hd Unit k p ε he
  exact ⟨D,hD.supplied⟩

theorem attain (h : Shannon F R) : BPregion F R := (universal h).basic

theorem full_region (F : Class X) (R : ι → ℝ) : Universal F R ↔ Shannon F R :=
  ⟨fun h ↦ converse h.basic.operational,universal⟩

theorem both_sequence (Y : Type) [Fintype Y] [Nonempty Y] (h : Shannon F R) :
    ∃ (d : ℕ) (D : ℕ → Coupled X),∀ n,(D n).Both Y F R d n n (1/((n:ℝ)+1)) := by
  obtain ⟨d,hd⟩ := (universal h).2
  choose D hD using fun n ↦ hd Y n n (1/((n:ℝ)+1)) (by positivity)
  exact ⟨d,D,hD⟩

/-- The entire closed compound region for every finite number of users. -/
theorem region (F : Class X) (R : ι → ℝ) :
    (BPregion F R ↔ Shannon F R) ∧ (Operational F R ↔ Shannon F R) :=
  ⟨⟨fun h ↦ converse h.operational,attain⟩,⟨converse,fun h ↦ (attain h).operational⟩⟩

theorem diagonal (h : Shannon F R) :
    ∃ (d : ℕ) (D : ℕ → Coupled X),∀ n,(D n).Certified F R d n n (1/((n:ℝ)+1)) := by
  obtain ⟨d,hd⟩ := (attain h).2
  choose D hD using fun n ↦ hd n n (1/((n:ℝ)+1)) (by positivity)
  exact ⟨d,D,hD⟩

end MAC
end
end Capacity


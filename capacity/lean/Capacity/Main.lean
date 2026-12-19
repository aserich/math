module

public import Capacity.Execution
public import Capacity.BinaryBP
public import Capacity.Tanner
public import Capacity.Conditional
public import Capacity.DMC

/-! The coding theorem stated with physical block errors, ordinary
sequence limits and Boolean programs. The converse allows arbitrary
separate encoding functions and a different joint decoder per channel. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace MAC

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]
  {F : Class X} {R : ι → ℝ} {Y : Type} [Fintype Y] [Nonempty Y]

namespace Coupled
variable (D : Coupled X) (Y : Type) [Fintype Y] [Nonempty Y]

/-- Every length, cost and degree here refers to the same data graph.
Only the supplied-table program cost uses an alphabet cutoff. -/
structure Bounds (R : ι → ℝ) (d n : ℕ) : Prop where
  degree : D.A.U.P.d = d
  graph : ∀ w,D.C.accepts w ↔ ∃! b,D.C.input b = w
  matrix : (D.A.net D.s).Regular D.C.K d
  parity : D.A.edges D.s = D.A.rows D.s*32
  wires : (D.A.wireBudget D.s:ℝ) ≤ D.tx.size*(35*d * ∑ i,(positive R i + 2))
  rounds : 2^(2^D.A.rounds D.s) ≤ D.tx.size
  trainingLength : ((D.trained Y).size - D.tx.size)^(n+1) ≤ D.tx.size
  encode : ∀ i,D.tx.Sends i (D.tx.size^3)
  withPrefix : ∀ i,(D.trained Y).Sends i (D.tx.size^3)
  supplied : ∀ W : Ch (Input X), Fintype.card W.Y ≤ n → D.tx.Receives n (D.read W)
  common : (D.trained Y).Receives n (D.learn Y)

omit [∀ i,Fintype (X i)] [Nonempty Y] in
theorem prefix_size :
    (D.trained Y).size = D.A.overhead D.V Y D.s + D.tx.size := by
  rw [D.tx_size]
  exact D.A.lengths D.V Y D.s

theorem bounds {d n : ℕ} {ε : ℝ} (h : D.Both Y F R d n n ε) : D.Bounds Y R d n := by
  obtain ⟨enc,dec⟩ := h.supplied.programs
  obtain ⟨enc',dec'⟩ := h.programs
  have hd : 2 ≤ (D.A.net D.s).depth := by
    change 2 ≤ 4*(D.A.T+D.s)
    have ht := D.A.step.time_pos
    omega
  have hw : (D.A.net D.s).Regular D.C.K d := by
    rw [← h.supplied.degree]
    exact (D.A.net D.s).regular D.C.K hd
  refine ⟨h.supplied.degree,D.C.graph,hw,D.A.row_degree D.s,?_,?_,?_,?_,?_,dec,dec'⟩
  · rw [D.tx_size]
    exact h.supplied.wires
  · rw [D.tx_size]
    exact h.supplied.depth
  · rw [prefix_size,Nat.add_sub_cancel,D.tx_size]
    exact h.overhead
  · rw [D.tx_size]
    exact enc
  rw [D.tx_size]
  exact enc'

end Coupled

/-- Arbitrary physical code sequence, with the transition table
available to the decoder. -/
def Approachable (F : Class X) (R : ι → ℝ) :=
  ∃ E : ℕ → Transmission X,
    Tendsto (fun n ↦ (E n).size) atTop atTop ∧
    (∀ i,Tendsto (fun n ↦ (E n).rate i) atTop (𝓝 (R i))) ∧
    ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop, ∀ W,F W → ∃ f,error W (E n).send f ≤ ε

omit [∀ i,Fintype (X i)] in
theorem Approachable.operational (h : Approachable F R) : Operational F R := by
  obtain ⟨E,hs,hr,he⟩ := h
  constructor
  · intro i
    exact ge_of_tendsto (hr i) (Eventually.of_forall fun n ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro ε hε
  have ht := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hs) (a:=(1:ℝ))
  have hi : ∀ᶠ n in atTop,∀ i,|(E n).rate i-R i| ≤ ε := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (hr i) ε hε] with n hn
    rw [Real.dist_eq] at hn
    exact hn.le
  obtain ⟨n,h1,h2,h3⟩ := ((ht.eventually_le_const hε).and (hi.and (he ε hε))).exists
  exact ⟨E n,h1,h2,h3⟩

/-- Joint BP coding with a single sparse data sequence. The training
alphabet is fixed, while supplied decoding covers arbitrary finite
output alphabets. Uniform uses all powers of the physical blocklength. -/
def CoupledSequence (F : Class X) (R : ι → ℝ) (Y : Type) [Fintype Y] [Nonempty Y] :=
  ∃ (d : ℕ) (D : ℕ → Coupled X), 0 < d ∧
    (∀ n,(D n).Bounds Y R d n) ∧
    Tendsto (fun n ↦ (D n).tx.size) atTop atTop ∧
    Tendsto (fun n ↦ ((D n).trained Y).size) atTop atTop ∧
    (∀ i,Tendsto (fun n ↦ (D n).tx.rate i) atTop (𝓝 (R i))) ∧
    (∀ i,Tendsto (fun n ↦ ((D n).trained Y).rate i) atTop (𝓝 (R i))) ∧
    Uniform F Y D

omit [∀ i,Fintype (X i)] in
theorem CoupledSequence.approachable (h : CoupledSequence F R Y) : Approachable F R := by
  obtain ⟨_,D,_,_,hs,_,hr,_,he⟩ := h
  refine ⟨fun n ↦ (D n).tx,hs,hr,fun ε hε ↦ ?_⟩
  filter_upwards [he 0 ε hε] with n hn
  intro W hW
  exact ⟨(D n).read W,by simpa only [pow_zero,one_mul,Coupled.failure] using hn.1 W hW⟩

variable [Nonempty ι]

theorem coding (Y : Type) [Fintype Y] [Nonempty Y] (h : Shannon F R) :
    CoupledSequence F R Y := by
  obtain ⟨d,D,hb,hs,hp,hr,hr',he⟩ := capacity_sequence Y h
  refine ⟨d,D,?_,fun n ↦ (D n).bounds Y (hb n),?_,hp,hr,hr',he⟩
  · rw [← (hb 0).supplied.degree]
    exact (D 0).A.U.P.hd
  simpa only [Coupled.tx_size] using hs

theorem joint_coding (F : Class X) (R : ι → ℝ) (Y : Type) [Fintype Y] [Nonempty Y] :
    (Approachable F R ↔ Shannon F R) ∧
    (CoupledSequence F R Y ↔ Shannon F R) :=
  ⟨⟨fun h ↦ converse h.operational,fun h ↦ (coding Y h).approachable⟩,
    ⟨fun h ↦ converse h.approachable.operational,coding Y⟩⟩

/-- The cut inequalities written directly in conditional output entropies. -/
theorem explicit_region (F : Class X) (R : ι → ℝ) (Y : Type) [Fintype Y] [Nonempty Y] :
    CoupledSequence F R Y ↔
      (∀ i,0 ≤ R i) ∧ ∀ ε : ℝ,0 < ε → ∃ D : Design X,
        ∀ W,F W → ∀ S : Finset ι, (∑ i ∈ S,R i) ≤
          D.law.E (fun j ↦ givenOther W (D.use j) S) -
          D.law.E (fun j ↦ givenAll W (D.use j)) + ε := by
  rw [(joint_coding F R Y).2]
  simp only [Shannon,total,Design.rate_entropy]

/-- A fixed alphabet and a single decoding function at each length.
The function is chosen before the transition table. -/
def CommonSequence (G : Table X Y → Prop) (R : ι → ℝ) :=
  ∃ (E : ℕ → Transmission X) (f : ∀ n, ((E n).T → Y) → Net.Payload (E n).bits),
    Tendsto (fun n ↦ (E n).size) atTop atTop ∧
    (∀ i,Tendsto (fun n ↦ (E n).rate i) atTop (𝓝 (R i))) ∧
    ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop, ∀ w,G w → error (Ch.table w) (E n).send (f n) ≤ ε

omit [∀ i,Fintype (X i)] [Nonempty ι] [Nonempty Y] in
theorem CommonSequence.approachable {G : Table X Y → Prop} (h : CommonSequence G R) :
    Approachable (tables G) R := by
  obtain ⟨E,f,hs,hr,he⟩ := h
  refine ⟨E,hs,hr,fun ε hε ↦ ?_⟩
  filter_upwards [he ε hε] with n hn
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨f n,hn w hw⟩

omit [∀ i,Fintype (X i)] [Nonempty ι] in
theorem CoupledSequence.common {G : Table X Y → Prop} (h : CoupledSequence (tables G) R Y) :
    CommonSequence G R := by
  obtain ⟨_,D,_,_,_,hs,_,hr,he⟩ := h
  refine ⟨fun n ↦ (D n).trained Y,fun n ↦ (D n).learn Y,hs,hr,fun ε hε ↦ ?_⟩
  filter_upwards [he 0 ε hε] with n hn
  intro w hw
  simpa only [pow_zero,one_mul] using hn.2 w ⟨w,hw,rfl⟩

theorem joint_compound (G : Table X Y → Prop) (R : ι → ℝ) :
    (CommonSequence G R ↔ Shannon (tables G) R) ∧
    (CoupledSequence (tables G) R Y ↔ CommonSequence G R) :=
  ⟨⟨fun h ↦ converse h.approachable.operational,fun h ↦ (coding Y h).common⟩,
    ⟨CoupledSequence.common,fun h ↦ coding Y (converse h.approachable.operational)⟩⟩

end MAC

namespace DMC
open MAC
variable {A : Type} [Fintype A]

theorem common_sequence (Y : Type) [Fintype Y] [Nonempty Y] (F : Ch A → Prop) (r : ℝ) :
    CoupledSequence (family F) (fun _ ↦ r) Y ↔
      0 ≤ r ∧ ∃ p : FD A,∀ W,F W → r ≤ W.info p :=
  (joint_coding _ _ _).2.trans (common F r)

/-- Reindex a class of one-sender transition tables as MAC tables. -/
def oneSender {Y : Type} [Fintype Y] (G : (A → FD Y) → Prop) :
    Table (Single A) Y → Prop :=
  fun w ↦ ∃ v, G v ∧ w = fun x ↦ v (x ())

theorem learned_sequence {Y : Type} [Fintype Y] [Nonempty Y]
    (G : (A → FD Y) → Prop) (r : ℝ) :
    (CoupledSequence (tables (oneSender G)) (fun _ ↦ r) Y ↔
      CommonSequence (oneSender G) (fun _ ↦ r)) ∧
    (CommonSequence (oneSender G) (fun _ ↦ r) ↔
      0 ≤ r ∧ ∃ p : FD A,∀ v,G v → r ≤ (Ch.table v).info p) := by
  let F : Ch A → Prop := fun W ↦ ∃ v,G v ∧ W = Ch.table v
  have he : tables (oneSender G) = family F := by
    funext W
    apply propext
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨Ch.table v,⟨v,hv,rfl⟩,rfl⟩
    rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
  obtain ⟨h,h'⟩ := joint_compound (oneSender G) (fun _ ↦ r)
  refine ⟨h',h.trans ?_⟩
  rw [he,common]
  refine and_congr_right (fun _ ↦ exists_congr fun p ↦ ⟨?_,?_⟩)
  · exact fun hp v hv ↦ hp (Ch.table v) ⟨v,hv,rfl⟩
  rintro hp _ ⟨v,hv,rfl⟩
  exact hp v hv

theorem capacity_sequence [Nonempty A] (Y : Type) [Fintype Y] [Nonempty Y]
    (W : Ch A) (r : ℝ) :
    CoupledSequence (family (· = W)) (fun _ ↦ r) Y ↔ 0 ≤ r ∧ r ≤ W.capacity :=
  (joint_coding _ _ _).2.trans ((full_region _ _).symm.trans (capacity W r))

theorem endpoint_sequence [Nonempty A] (Y : Type) [Fintype Y] [Nonempty Y] (W : Ch A) :
    CoupledSequence (family (· = W)) (fun _ ↦ W.capacity) Y :=
  coding Y ((full_region _ _).mp (endpoint W))

end DMC
end
end Capacity


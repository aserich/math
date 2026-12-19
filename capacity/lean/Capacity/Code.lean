module

public import Capacity.Words
public import Capacity.PinRisk

/-! Communication with independent, uniformly distributed messages. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net
variable {ι : Type} (N : Net ι) (M : ι → ℕ)
abbrev Payload := (i : ι) → Bits (M i)

set_option genInjectivity false in
structure Code where
  K : N.Keys
  d : N.Sheet
  gen : N.Matrices K M

def shortening (K : N.Keys) (gen : N.Matrices K M) : N.Reveal := by
  classical
  exact ⟨fun l v j ↦ if (l,Sum.inl j.2) ∈ (gen j.1).pins then v j else 0,
    fun l j v ↦ if (l,Sum.inr j.2) ∈ (gen j.1).pins then v else 0⟩

namespace Code
variable {N : Net ι} {M : ι → ℕ} (C : N.Code M)

def linear (b : Payload M) : N.Sheet := N.join fun i ↦ (C.gen i).encode (b i)
def input (b : Payload M) : N.Sheet := C.d + C.linear b

def sender (i : ι) (b : Bits (M i)) : N.Loc → Bits (N.P.n i) :=
  fun l j ↦ (C.d l).1 ⟨i,j⟩ + (C.gen i).encode b (l,.inl j)

theorem separate (b : Payload M) (l : N.Loc) (j : N.P.Coord) :
    (C.input b l).1 j = C.sender j.1 (b j.1) l j.2 := rfl

theorem same (b : Payload M) : N.Compatible C.K (C.input b) C.d := by
  intro i
  rw [input,N.select_add,linear,N.select_join,map_add,Binary.Generator.check,add_zero]

def short (w : N.Sheet) :=
  ∀ i, ∀ a ∈ (C.gen i).pins,N.select w i a = N.select C.d i a

theorem frozen (b : Payload M) : C.short (C.input b) := by
  intro i a ha
  rw [input,select_add,linear,select_join,Pi.add_apply,Binary.Generator.freeze _ _ _ ha,add_zero]

def reveal := N.shortening M C.K C.gen
def side := C.reveal.allow C.d

theorem short_iff (w : N.Sheet) :
    C.short w ↔
      (∀ l,C.reveal.vis l (w l).1 = C.reveal.vis l (C.d l).1) ∧
      (∀ l j,C.reveal.hid l j ((w l).2 j) = C.reveal.hid l j ((C.d l).2 j)) := by
  constructor
  · intro h
    constructor
    · intro l
      funext j
      simp only [reveal,shortening]
      split
      · exact h j.1 (l,.inl j.2) (by assumption)
      rfl
    intro l j
    simp only [reveal,shortening]
    split
    · exact h j.1 (l,.inr j.2) (by assumption)
    rfl
  rintro ⟨hv,hp⟩ i ⟨l,j|j⟩ ha
  · have he := congrFun (hv l) ⟨i,j⟩
    simp only [reveal,shortening,ha,ite_true] at he
    exact he
  have he := hp l ⟨i,j⟩
  simp only [reveal,shortening,ha,ite_true] at he
  exact he

theorem side_equal (b : Payload M) : C.reveal.allow (C.input b) = C.side := by
  obtain ⟨hv,hp⟩ := (C.short_iff _).mp (C.frozen b)
  unfold side Reveal.allow
  congr 1
  · funext l u
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,hv]
  funext l j u
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,hp]

def recover (w : N.Sheet) : Payload M :=
  fun i ↦ (C.gen i).recover (N.select (w-C.d) i)

@[simp] theorem recover_input (b : Payload M) : C.recover (C.input b) = b := by
  funext i
  rw [recover,input,add_sub_cancel_left,linear,select_join,Binary.Generator.correct]

variable [Fintype ι] [DecidableEq ι] (Q : Ch N.P.Visible)

def receiver (t : ℕ) (Y : N.Loc → Q.Y) := C.recover (N.output C.side C.K C.d t Q Y)

theorem event_le (t : ℕ) (b : Payload M) (Y : N.Loc → Q.Y) :
    flag (C.receiver Q t Y ≠ b) ≤ C.reveal.tally C.K Q t (C.input b) Y := by
  refine le_trans ?_ (N.union_all (C.input b) (N.posterior BP.normalize (C.reveal.allow (C.input b)) C.K
    (N.syndrome C.K (C.input b)) (N.pin (C.input b)) (N.weights Q Y) t))
  apply flag_mono
  intro hn he
  apply hn
  unfold receiver
  unfold output
  rw [C.side_equal,N.syndrome_equal (C.same b),N.pins_equal (C.same b)] at he
  rw [he,recover_input]

def failure (t : ℕ) : ℝ :=
  (FD.unif (Payload M)).E fun b ↦ (N.channel Q (C.input b)).E fun y ↦
    flag (C.receiver Q t y ≠ b)

theorem failure_nn (t : ℕ) : 0 ≤ C.failure Q t :=
  FD.nonneg _ fun _ ↦ FD.nonneg _ fun _ ↦ flag_nn _

theorem failure_le (t : ℕ) :
    C.failure Q t ≤ (FD.unif (Payload M)).E fun b ↦ C.reveal.risk C.K Q t (C.input b) :=
  FD.mono _ fun b ↦ FD.mono _ (C.event_le Q t b)

end Code

variable [Fintype ι] [DecidableEq ι] (Q : Ch N.P.Visible)

theorem offset_risk (K : N.Keys) (gen : N.Matrices K M) (b : Payload M) (t : ℕ) :
    (FD.unif N.Sheet).E (fun d ↦ (N.shortening M K gen).risk K Q t ((Code.mk K d gen).input b)) =
    (FD.unif N.Sheet).E (fun w ↦ (N.shortening M K gen).risk K Q t w) := by
  let v := N.join fun i ↦ (gen i).encode (b i)
  exact (FD.map_E _ (Equiv.addRight v) (fun w ↦ (N.shortening M K gen).risk K Q t w)).symm.trans
    (congrArg (fun r ↦ r.E (fun w ↦ (N.shortening M K gen).risk K Q t w)) (FD.unif_map_equiv (Equiv.addRight v)))

theorem random_code (gen : ∀ K,N.Matrices K M) {δ : ℝ} {J T : ℕ}
    (hs : N.P.Steps δ N.F.w N.F.L J T) (hm : N.P.Meets Q δ)
    (s : ℕ) (ht : 4*(T+s) ≤ N.depth) :
    (FD.unif N.Keys).E (fun K ↦ (FD.unif N.Sheet).E fun d ↦
      (Code.mk K d (gen K)).failure Q (T+s)) ≤
    Fintype.card N.Loc * (N.P.C * (tailZ s/2)) := by
  refine le_trans ?_ (Reveal.full_bound Q (fun K ↦ N.shortening M K (gen K)) hs hm s ht)
  apply FD.mono
  intro K
  refine (FD.mono _ (fun d ↦ (Code.mk K d (gen K)).failure_le Q (T+s))).trans_eq ?_
  rw [FD.swap]
  exact (FD.agree _ fun b ↦ N.offset_risk M Q K (gen K) b (T+s)).trans (FD.const _ _)

end Net
end
end Capacity


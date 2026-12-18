module
public import Erasure.Secants

@[expose] public section
namespace OnePool.Erasure.Binary
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

/-! A binary linear code is a set closed under coordinatewise XOR,
with no presentation, systematic form or independence of rows required. -/
variable {I : Type} [Fintype I]

structure Code (I : Type) [Fintype I] where
  words : Finset (I → Bool)
  zero : (fun _ => false) ∈ words
  plus : ∀ {u v}, u ∈ words → v ∈ words → (fun i => u i ^^ v i) ∈ words

def flip (z u : I → Bool) : I → Bool := fun i => u i ^^ z i

omit [Fintype I] in
theorem flip_invol (z : I → Bool) : Function.Involutive (flip z) := by
  intro u
  ext i
  simp [flip]

def view (s u : I → Bool) : I → Bool :=
  fun i => if s i then false else u i

open scoped Classical
namespace Code
variable (C : Code I) (s : I → Bool) (i : I)

def kernel : Finset (I → Bool) :=
  C.words.filter fun u => ∀ j, s j = false → u j = false

def compatible (o : I → Bool) := C.words.filter fun u => view s u = o

def bits : ℝ := log (C.kernel s).card / log 2

def free : Prop := ∃ z ∈ C.kernel s, z i = true

theorem positive : 0 < ((C.kernel s).card:ℝ) := by
  exact_mod_cast card_pos.mpr (show (C.kernel s).Nonempty from
    ⟨_,mem_filter.mpr ⟨C.zero, fun _ _ => rfl⟩⟩)

omit [Fintype I] in
theorem view_eq {u v : I → Bool} :
    view s u = view s v ↔ ∀ j, s j = false → u j = v j := by
  constructor
  · intro h j hj
    simpa [view,hj] using congrFun h j
  intro h; ext j
  cases hj : s j
  · simp [view,hj,h j hj]
  simp [view,hj]

theorem shift_view {z : I → Bool} (hz : z ∈ C.kernel s) (u : I → Bool) :
    view s (flip z u) = view s u := by
  rw [view_eq]
  intro j hj
  simp [flip,(mem_filter.mp hz).2 j hj]

theorem diff_hidden {u v : I → Bool} (hu : u ∈ C.words) (hv : v ∈ C.words)
    (he : view s u = view s v) : flip v u ∈ C.kernel s := by
  refine mem_filter.mpr ⟨C.plus hu hv,fun j hj => ?_⟩
  simp [flip,(view_eq s).mp he j hj]

/-- Every posterior fibre is an affine translate. -/
theorem fibre {u} (hu : u ∈ C.words) :
    (C.compatible s (view s u)).card = (C.kernel s).card := by
  refine card_bij' (fun v _ => flip u v) (fun v _ => flip u v)
    (fun v hv => C.diff_hidden s (mem_filter.mp hv).1 hu (mem_filter.mp hv).2)
    (fun v hv => mem_filter.mpr ⟨C.plus (mem_filter.mp hv).1 hu, ?_⟩)
    (fun v _ => flip_invol u v) (fun v _ => flip_invol u v)
  rw [view_eq]
  intro j hj
  simp [flip,(mem_filter.mp hv).2 j hj]

theorem kernel_invariant {z v} (hz : z ∈ C.kernel s) (hv : v ∈ C.kernel s) :
    flip z v ∈ C.kernel s := by
  refine mem_filter.mpr ⟨C.plus (mem_filter.mp hv).1 (mem_filter.mp hz).1,fun j hj => ?_⟩
  simp [flip,(mem_filter.mp hv).2 j hj,(mem_filter.mp hz).2 j hj]

theorem halves (h : C.free s i) :
    #((C.kernel s).filter fun z => z i = true) =
    #((C.kernel s).filter fun z => z i = false) := by
  obtain ⟨z,hz,hj⟩ := h
  refine card_bij' (fun v _ => flip z v) (fun v _ => flip z v) ?_ ?_
    (fun v _ => flip_invol z v) (fun v _ => flip_invol z v)
  all_goals
    intro v hv
    exact mem_filter.mpr ⟨C.kernel_invariant s hz (mem_filter.mp hv).1,
      by simp [flip,hj,(mem_filter.mp hv).2]⟩

variable [DecidableEq I]
def pivotal (C : Code I) (i : I) (s : I → Bool) :=
  if C.free (Function.update s i true) i then (1:ℝ) else 0

theorem pivotal_mono : Monotone (C.pivotal i) := by
  intro s r h
  unfold pivotal
  split_ifs with ha hb <;> norm_num
  apply hb
  obtain ⟨z,hz,hj⟩ := ha
  have hm : Function.update s i true ≤ Function.update r i true := by
    intro j
    by_cases hj : j = i
    · simp [hj]
    simpa [hj] using h j
  exact ⟨z,mem_filter.mpr ⟨(mem_filter.mp hz).1,fun j hh => (mem_filter.mp hz).2 j
    (le_antisymm ((hm j).trans_eq hh) (Bool.false_le _))⟩,hj⟩

theorem keep :
    ((C.kernel (Function.update s i true)).filter fun z => z i = false) =
    C.kernel (Function.update s i false) := by
  ext x
  rw [mem_filter,kernel,kernel,mem_filter,mem_filter]
  constructor
  · rintro ⟨⟨hx,hh⟩,hj⟩
    refine ⟨hx,fun j ht => ?_⟩
    by_cases he : j = i
    · rwa [he]
    exact hh j (by simpa [he] using ht)
  rintro ⟨hx,hh⟩
  refine ⟨⟨hx,fun j ht => hh j ?_⟩,hh i (by simp)⟩
  by_cases he : j = i
  · simp [he]
  simpa [he] using ht

theorem increment : step C.bits i = C.pivotal i := by
  ext s
  let r := Function.update s i true
  have hc : #((C.kernel r).filter fun z => z i = true) +
      #((C.kernel r).filter fun z => z i = false) = #(C.kernel r) := by
    simpa using card_filter_add_card_filter_not (s:=C.kernel r) (fun z => z i = true)
  have he := C.keep s i
  have hp := C.positive (Function.update s i false)
  rw [step,bits,bits,pivotal]
  split
  · next h =>
    rw [C.halves _ _ h,he,← two_mul] at hc
    rw [← hc,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hp.ne',add_div,
      div_self (log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  next h =>
    have hz : ((C.kernel r).filter fun x => x i = true) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun x hx =>
        h ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    rw [hz,card_empty,zero_add,he] at hc
    rw [← hc,sub_self]

theorem pivotal_free :
    (if C.free s i then (1:ℝ) else 0) = if s i then C.pivotal i s else 0 := by
  cases hs : s i
  · have hh : ¬ C.free s i := by
      rintro ⟨z,hz,hj⟩
      exact Bool.false_ne_true (((mem_filter.mp hz).2 _ hs).symm.trans hj)
    simp [hh]
  have he : Function.update s i true = s := by rw [← hs,Function.update_eq_self]
  simp [pivotal,he]
end Code
end
end OnePool.Erasure.Binary

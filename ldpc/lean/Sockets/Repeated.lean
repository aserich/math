module
public import Sockets.Reveal

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}
variable {I T : Type} {f g : (S → ℝ) → ℝ}

variable [Fintype S] {p q : Dist S} {c C : ℝ}

variable {U V : I → Rate S} {μ ν : Trial S} {m l : ℕ}

def copies (L : Rate S) (m : ℕ) := stack fun _ : Fin m => L

omit [Fintype S] in
@[simp] theorem copies_zero (L : Rate S) : copies L 0 = skipObs := stack_nil _

omit [Fintype S] in
theorem copies_next (L : Rate S) (m : ℕ) : copies L (m+1) = L ⋆ₛ copies L m :=
  stack_next _

omit [Fintype S] in
theorem copies_add (L : Rate S) (m l : ℕ) :
    copies L (m+l) = copies L m ⋆ₛ copies L l := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,copies_next,ih,copies_next,together_assoc]

omit [Fintype S] in
theorem copies_succ (L : Rate S) (m : ℕ) : copies L (m+1) = copies L m ⋆ₛ L := by
  rw [copies_add,copies_next,copies_zero,together_skip]

omit [Fintype S] in
theorem Block.repeatN (r : Block L a) (m : ℕ) : Block (Sockets.copies L m) (a^m) :=
  stack_block r.ge fun _ => r

theorem Block.copy_gain (r : Block L a) (m : ℕ) (p : Dist S) :
    m * gain L p ≤ gain (copies L m) p ∧
    gain (copies L m) p ≤ m * av (out p (copies L m)) (gain L) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := r.repeatN m
    have hu := h.learn r.toChan p (gain L) r.gain_convex
    have hl := bary_jensen (h.bary p) r.gain_convex
    rw [copies_succ,h.chain r.toChan,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact ⟨add_le_add ih.1 hl,add_le_add (ih.2.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))) hu⟩

theorem Block.copy_le (r : Block L a) (m : ℕ) (p : Dist S)
    (hc : ∀ x ∈ Set.Icc 0 a, phi x ≤ C) : gain (copies L m) p ≤ m * C := by
  refine (r.copy_gain m p).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (av_mono _ r.gain_ct continuous_const (r.gain_le hc)).trans_eq (av_const _ _)

theorem Change.copies (h : Change L K c) (r : Block L a) (s : Block K a) (m : ℕ) :
    Change (copies L m) (copies K m) (m*c) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Sockets.copies] using
    change_stack (k := m) (D := fun _ => L) (E := fun _ => K)
      (c := fun _ => c) r.ge (fun _ => r) (fun _ => s) fun _ => h

theorem Mask.copies {P : S → S → Prop} (h : Mask P L c) (r : Block L a) (m : ℕ) :
    Mask P (copies L m) (m*c) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Sockets.copies] using
    mask_stack (k := m) (D := fun _ => L) (c := fun _ => c) r.ge (fun _ => r) fun _ => h

theorem out_pick [Fintype I] (w : Dist I) (hb : 1 ≤ b) (h : ∀ i, Block (U i) b)
    (p : Dist S) {F : Dist S → ℝ} (hF : Continuous F) :
    av (out p (pick w U)) F = w.E fun i => av (out p (U i)) F := by
  simp only [(pick_block w hb h).out_test p hF,pick,fun i => (h i).out_test p hF]

omit [Fintype S] in
theorem times_pick [Fintype I] (r : Block L a) (w : Dist I) (U : I → Rate S) :
    L ⋆ₛ pick w U = pick w (fun i => L ⋆ₛ U i) :=
  funext fun f => r.atom.commute w (fun u i => U i fun v => f (u*v))

omit [Fintype S] in
theorem pick_times [Fintype I] (w : Dist I) (U : I → Rate S) (K : Rate S) :
    pick w U ⋆ₛ K = pick w (fun i => U i ⋆ₛ K) := rfl

def Dominated (L K : Rate S) := ∀ p : Dist S, Below (out p L) (out p K)

theorem Dominated.before (ho : Dominated L K) (l : Block L a) (k : Block K b)
    (r : Block M d) : Dominated (M ⋆ₛ L) (M ⋆ₛ K) := by
  intro p f hf
  rw [r.tower l.toChan p hf.ct,r.tower k.toChan p hf.ct]
  exact av_mono _ ((av_ct hf.ct).comp l.out_ct) ((av_ct hf.ct).comp k.out_ct)
    fun q => ho q f hf

theorem Dominated.copies (ho : Dominated L K) (l : Block L a) (k : Block K b)
    (m : ℕ) : Dominated (copies L m) (copies K m) := by
  induction m with
  | zero => simp only [copies_zero];exact fun _ => Below.refl _
  | succ m ih =>
    rw [copies_next L,copies_next K]
    have hx := Dominated.before ho l k (l.repeatN m)
    rw [(l.repeatN m).exchange l,(l.repeatN m).exchange k] at hx
    exact fun p => (hx p).trans (ih.before (l.repeatN m) (k.repeatN m) k p)

theorem dominated_pick [Fintype I] (w : Dist I) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ∀ i, Block (U i) a) (r : ∀ i, Block (V i) b)
    (ho : ∀ i, Dominated (U i) (V i)) : Dominated (pick w U) (pick w V) := by
  intro p f hf
  rw [out_pick w ha h p hf.ct,out_pick w hb r p hf.ct]
  exact w.mono fun i => ho i p f hf
end
end Sockets


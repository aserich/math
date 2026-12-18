module
public import Sockets.Invariant

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {n j N : ℕ} {a b d u C : ℝ} {D E L K : Rate S}
  {p : Dist S} {F : Dist S → ℝ} {I : Type} [Fintype I] {U : I → Rate S}

def fee (p : Dist S) (F : Dist S → ℝ) (u : ℝ) (L : Rate S) :=
  u * gain L p - av (out p L) F

theorem fee_pick (w : Dist I) (hb : 1 ≤ b) (l : ∀ i, Block (U i) b)
    (p : Dist S) (hf : Continuous F) (u : ℝ) :
    fee p F u (pick w U) = w.E fun i => fee p F u (U i) := by
  simp only [fee,gain_pick,out_pick w hb l p hf,w.sub,w.left]

theorem fee_change (l : Block L a) (r : Block K b) (h : Change L K d)
    (p : Dist S) (hf : Continuous F) (hh : ∀ q, |F q| ≤ C) (hu : |u| ≤ 1) :
    |fee p F u L - fee p F u K| ≤ d + 2*C := by
  rw [fee,fee,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (h.gain l r p)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (av_bound _ hf hh) (av_bound _ hf hh))

theorem fee_copies (r : Block D b) (s : Block E b)
    (p : Dist S) (F : Dist S → ℝ) (u : ℝ)
    (h : ∀ {a : ℝ} {L : Rate S}, Block L a →
      |fee p F u (L ⋆ₛ D) - fee p F u (L ⋆ₛ E)| ≤ C)
    (j : ℕ) {a : ℝ} {L : Rate S} (l : Block L a) :
    |fee p F u (L ⋆ₛ copies D j) - fee p F u (L ⋆ₛ copies E j)| ≤ j*C := by
  induction j generalizing L a with
  | zero => simp
  | succ j ih =>
    rw [copies_next,copies_next,← together_assoc,← together_assoc,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (fee p F u ((L ⋆ₛ D) ⋆ₛ copies E j)) _).trans
      (add_le_add (ih (l.times r)) ?_)
    rw [together_assoc,together_assoc,r.exchange (s.repeatN j),s.exchange (s.repeatN j),
      ← together_assoc,← together_assoc]
    exact h (l.times (s.repeatN j))

variable [Nonempty S] [NeZero n] {Z : Rate (Config S (n+1))}
  {G : Dist (Config S (n+1)) → ℝ}

theorem uniform_split (f : Fin (n+1) → ℝ) :
    (uni (n+1)).E f - (uni n).E (fun i => f i.succ) =
      (f 0 - (uni n).E (fun i => f i.succ)) / (n+1:ℝ) := by
  have hn := cast_pos n
  simp only [uni,Dist.uniform_E,Fintype.card_fin,Nat.cast_succ,Fin.sum_univ_succ]
  field_simp
  ring

theorem Block.fee_disclosure (l : Block Z a) (p : Dist (Config S (n+1)))
    (hf : Continuous G) (hh : ∀ q, |G q| ≤ C) (hu : |u| ≤ 1) :
    |fee p G u (Z ⋆ₛ disclosure S (n+1)) -
      fee p G u (Z ⋆ₛ pull (disclosure S n) old)| ≤
        (4*Fintype.card S + 2*C)/(n+1:ℝ) := by
  let V (i : Fin (n+1)) := revealAt (fun z : Config S (n+1) => z i)
  have he : pull (disclosure S n) old = pick (uni n) (fun i => V i.succ) := rfl
  have hv : ∀ i, Block (Z ⋆ₛ V i) (a * Fintype.card S) := fun _ => l.times (reveal_block _)
  rw [he,disclosure,times_pick l,times_pick l,
    fee_pick _ (hv 0).ge hv p hf,fee_pick _ (hv 0).ge (U := fun i : Fin n => Z ⋆ₛ V i.succ)
      (fun i => hv i.succ) p hf,
    uniform_split (fun i => fee p G u (Z ⋆ₛ V i)),abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← (uni n).const (fee p G u (Z ⋆ₛ V 0)),← Dist.sub]
  exact (uni n).abs_bound fun i => fee_change (hv 0) (hv i.succ)
    ((change_block (reveal_block _) (reveal_block _)).pre l) p hf hh hu

def oldPins (Z : Rate (Config S (n+1))) (j : ℕ) :=
  Z ⋆ₛ pull (copies (disclosure S n) j) old

theorem Block.fee_pins (l : Block Z a) (p : Dist (Config S (n+1)))
    (hf : Continuous G) (hh : ∀ q, |G q| ≤ C) (hu : |u| ≤ 1) (j : ℕ) :
    |fee p G u (pinsAt Z j) - fee p G u (oldPins Z j)| ≤
      j * ((4*Fintype.card S + 2*C)/(n+1:ℝ)) := by
  rw [pinsAt,oldPins,show pull (copies (disclosure S n) j) old =
    copies (pull (disclosure S n) old) j from pull_stack _ _]
  exact fee_copies (disclosure_block S (n+1)) ((disclosure_block S n).map old)
    p G u (fun r => r.fee_disclosure p hf hh hu) j l

end
end Sockets


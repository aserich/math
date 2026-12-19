module
public import OddSpin.TwoGrowth

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Conditional exchangeability of the two newest leaves

If their prescribed mutual height exceeds all the old constraints,
the two leaves satisfy the same list of constraints. Otherwise the
mutual constraint is equivalent to one extra constraint against
an old leaf. This avoids counting ranked tree shapes. -/

variable {T U : Shape} {i j l n : ℕ} {s t u : ℝ} {A B : Levels}

lemma twice_congr {f g : Shape → ℝ} (hT : Valid n T)
    (h : ∀ U, Valid (n+2) U → Agrees n T U → f U = g U) :
    twice n T f = twice n T g :=
  fresh_congr fun i _ x hx => fresh_congr fun j _ y hy =>
    h _ ((hT.add_valid i hx).add_valid j hy) ((add_agrees le_rfl).trans (add_agrees (by omega)))

def joint (n : ℕ) (A B : Levels) (s : ℝ) (U : Shape) :=
  yes (hit n A U n ∧ hit n B U (n+1) ∧ s ≤ U n (n+1))

lemma cross_below (h : Valid l U) (ht : s ≤ U i j) (hA : ∀ r < n, A r ≤ s) :
    hit n A U i → hit n A U j :=
  fun ha r hr => h.lift ((hA r hr).trans (ht.trans_eq (h.comm _ _))) (ha r hr)

lemma joint_high (h : Valid l U) (hA : ∀ i < n, A i ≤ s) (hB : ∀ i < n, B i ≤ s) :
    joint n A B s U = joint n B A s U := by
  unfold joint
  congr 1; apply propext
  constructor
  · rintro ⟨ha,hb,hu⟩
    exact ⟨cross_below h (hu.trans_eq (h.comm _ _)) hB hb,cross_below h hu hA ha,hu⟩
  · rintro ⟨hb,ha,hu⟩
    exact ⟨cross_below h (hu.trans_eq (h.comm _ _)) hA ha,cross_below h hu hB hb,hu⟩

def raise (B : Levels) (i : ℕ) (s : ℝ) := fun j => if j=i then max (B i) s else B j

lemma raise_eq (h : Valid l U) (hi : i < n) (hs : s ≤ A i)
    (hj : hit n A U j) (k : ℕ) :
    hit n (raise B i s) U k ↔ hit n B U k ∧ s ≤ U j k := by
  have hu := hs.trans (hj i hi)
  constructor
  · intro hb
    have hv := hb i hi
    simp only [raise,ite_true,max_le_iff] at hv
    refine ⟨fun a ha => ?_,h.lift hu (hv.2.trans_eq (h.comm _ _))⟩
    by_cases he : a=i
    · subst a; exact hv.1
    simpa [raise,he] using hb a ha
  · rintro ⟨hb,hv⟩ a ha
    by_cases he : a=i
    · subst a
      rw [raise,ite_eq_left rfl]
      exact max_le (hb _ hi) (h.lift (hv.trans_eq (h.comm _ _)) hu)
    simpa [raise,he] using hb a ha

lemma joint_left (h : Valid l U) (hi : i < n) (hs : s ≤ A i) :
    joint n A B s U = both n A (raise B i s) U := by
  rw [joint,both,yes_and]
  by_cases hA : hit n A U n
  · rw [raise_eq h hi hs hA]
  simp [hA]

lemma joint_right (h : Valid l U) (hi : i < n) (hs : s ≤ A i) :
    joint n B A s U = both n (raise B i s) A U := by
  rw [joint,both,← yes_and]
  by_cases hA : hit n A U (n+1)
  · rw [raise_eq h hi hs hA,h.comm n (n+1)]
    simp [hA]
  simp [hA]

lemma joint_lo (hn : 0 < n) (hT : Valid n T)
    (hA : ∀ i < n, A i ∈ Icc (0:ℝ) 1) (hB : ∀ i < n, B i ∈ Icc (0:ℝ) 1)
    (hi : i < n) (hs : s ≤ A i) :
    twice n T (joint n A B s) = twice n T (joint n B A s) := by
  have hb : ∀ j < n, raise B i s j ∈ Icc (0:ℝ) 1 := by
    intro j hj
    by_cases he : j=i
    · subst j; rw [raise,ite_eq_left rfl]
      exact ⟨(hB _ hi).1.trans (le_max_left _ _),max_le (hB _ hi).2 (hs.trans (hA _ hi).2)⟩
    simpa [raise,he] using hB _ hj
  exact (twice_congr hT fun _ h _ => joint_left (B:=B) h hi hs).trans
    ((commute hn hT hA hb).trans
      (twice_congr hT fun _ h _ => (joint_right h hi hs).symm))

theorem exchange_two (hn : 0 < n) (hT : Valid n T)
    (hA : ∀ i < n, A i ∈ Icc (0:ℝ) 1) (hB : ∀ i < n, B i ∈ Icc (0:ℝ) 1) (s : ℝ) :
    twice n T (joint n A B s) = twice n T (joint n B A s) := by
  by_cases ha : ∃ i < n, s ≤ A i
  · obtain ⟨i,hi,hs⟩ := ha; exact joint_lo hn hT hA hB hi hs
  by_cases hb : ∃ i < n, s ≤ B i
  · obtain ⟨i,hi,hs⟩ := hb; exact (joint_lo hn hT hB hA hi hs).symm
  push Not at ha hb
  exact twice_congr hT fun _ h _ =>
    joint_high h (fun i hi => (ha i hi).le) (fun i hi => (hb i hi).le)

lemma twice_left (n : ℕ) (T : Shape) (c : ℝ) (f : Shape → ℝ) :
    twice n T (fun U => c*f U) = c*twice n T f := by
  simp_rw [twice,fresh_scale]

lemma twice_integral {f : Shape → ℝ} {C : ℝ}
    (hn : 0 < n) (hf : Measurable f) (hb : ∀ T, |f T| ≤ C) :
    ∫ V, f V ∂law (n+2) =
      ((n:ℝ)+1)⁻¹ * ((n:ℝ)⁻¹ * ∫ T, twice n T f ∂law n) := by
  rw [grow_integral (Nat.succ_pos n) hf hb,grow_integral hn (fresh_meas _ hf)
    (fun T => fresh_bd (n+1) T hb),Nat.cast_succ]
  rfl

end
end OddSpin.Tree

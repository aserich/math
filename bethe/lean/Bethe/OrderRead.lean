module
public import Bethe.OrderBorel

@[expose] public section
namespace Bethe.OrderBall
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

variable {T S : Tree} {X : T.Decor} {Y : S.Decor} {a : T.V} {b : S.V}
  {i j r k : ℕ} {D : Scope} {τ : ℝ}

/-- Unfolding one half-tree away from the specified bond. -/
def outward (X : T.Decor) (a : T.V) (i : ℕ) : Branch :=
  let rec go (v : T.V) (p : ℕ) : Branch
    | [] => (T.b v,(T.ports v).erase p,fun k => (T.w v k,X.tag v k))
    | k::l => go (T.move v k) (T.back v k) l
  go a i

def input (X : T.Decor) (a : T.V) (i : ℕ) : Input :=
  ((T.w a i,X.tag a i),outward X a i,outward X (T.move a i) (T.back a i))

theorem input_flip (X : T.Decor) (hi : i ∈ T.ports a) :
    input X (T.move a i) (T.back a i) =
      ((T.w a i,X.tag a i),outward X (T.move a i) (T.back a i),outward X a i) := by
  rw [input,T.reverse _ _ hi,T.twice _ _ hi,T.same _ _ hi]
  exact congrArg (fun z => ((T.w a i,z),outward X (T.move a i) (T.back a i),outward X a i))
    (X.symm a i hi)

theorem forward : next (outward X a i) k = outward X (T.move a k) (T.back a k) := by
  funext l; rfl

theorem moutward (X : T.Decor) (i : ℕ) : Measurable fun v => outward X v i := by
  apply Measurable.of_eval
  intro l
  induction l generalizing i with
  | nil =>
    exact T.mb.prodMk ((meas_discrete (fun s : Finset ℕ => s.erase i) T.mp).prodMk
      (Measurable.of_eval fun k => (T.mw k).prodMk (X.meas k)))
  | cons k l ih =>
    exact meas_select (f:=fun a p => outward X (T.move a k) p l)
      (fun p => (ih p).comp (T.mm k)) (T.mr k)

theorem minput (X : T.Decor) (i : ℕ) : Measurable fun v => input X v i :=
  ((T.mw i).prodMk (X.meas i)).prodMk ((moutward X i).prodMk
    (meas_select (f:=fun v p => outward X (T.move v i) p)
      (fun p => (moutward X p).comp (T.mm i)) (T.mr i)))

theorem record_outward :
    records D τ (r+1) (outward X a i) (outward Y b j) ↔
      D.P.mark (T.b a) = D.P.mark (S.b b) ∧
        ∃ e : ↥((T.ports a).erase i) ≃ ↥((S.ports b).erase j), ∀ z,
        (D.scene X (D.bin τ)).edge a z.val = (D.scene Y (D.bin τ)).edge b (e z).val ∧
        records D τ r (outward X (T.move a z.val) (T.back a z.val))
          (outward Y (S.move b (e z).val) (S.back b (e z).val)) := by
  rw [records_step]
  simp only [forward]
  rfl

theorem record_smaller {A B : Branch}
    (h : records D τ (r+1) A B) : records D τ r A B := by
  induction r generalizing A B with
  | zero => exact (records_step.mp h).1
  | succ r ih =>
    obtain ⟨hb,e,he⟩ := records_step.mp h
    exact records_step.mpr ⟨hb,e,fun k => ⟨(he k).1,ih (he k).2⟩⟩

theorem record_of_stem (h : (D.scene X (D.bin τ)).stem r a i =
    (D.scene Y (D.bin τ)).stem r b j) :
    records D τ r (outward X a i) (outward Y b j) := by
  induction r generalizing a b i j with
  | zero => exact (Tree.Ink.base (r:=0) (v:=a) (u:=b)
      (X:=D.scene X (D.bin τ)) (Y:=D.scene Y (D.bin τ)) h).1
  | succ r ih =>
    obtain ⟨h₀,e,he⟩ := Tree.Ink.stem_step.mp h
    have hh := Tree.Ink.stem_smaller h₀ (Nat.zero_le _)
    have hv := (Tree.Ink.base (r:=0) (v:=a) (u:=b)
      (X:=D.scene X (D.bin τ)) (Y:=D.scene Y (D.bin τ)) hh).1
    exact record_outward.mpr ⟨hv,e,fun k => ⟨(he k).1,ih (he k).2⟩⟩

/-- Adding one genuine line-graph step exposes the degrees at the
previous boundary, which the numerical codes include. -/
theorem stem_of_record (hi : i ∈ T.ports a) (hj : j ∈ S.ports b)
    (h : records D τ (r+1) (outward X a i) (outward Y b j)) :
    (D.scene X (D.bin τ)).stem r a i = (D.scene Y (D.bin τ)).stem r b j := by
  induction r generalizing a b i j with
  | zero =>
    obtain ⟨hb,e,_⟩ := record_outward.mp h
    have hn := Fintype.card_congr e
    simp only [Fintype.card_coe] at hn
    have hd : T.degree a = S.degree b := by
      unfold Tree.degree
      rw [← card_erase_add_one hi,← card_erase_add_one hj,hn]
    exact congrArg number (Prod.ext hb hd)
  | succ r ih =>
    obtain ⟨_,e,he⟩ := record_outward.mp h
    exact Tree.Ink.stem_step.mpr ⟨ih hi hj (record_smaller h),e,fun k =>
      ⟨(he k).1,ih (T.incidence _ _ (mem_erase.mp k.property).2)
        (S.incidence _ _ (mem_erase.mp (e k).property).2) (he k).2⟩⟩

end
end Bethe.OrderBall

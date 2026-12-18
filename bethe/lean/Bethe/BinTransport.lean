module
public import Bethe.ValuePolicy

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
namespace Scope
variable {I : Type} [Fintype I] (D : Scope) {w z : Sample I}

def Clear (w : Sample I) := Function.Injective fun i => D.bin (w.1 i)

variable {D}
omit [Fintype I] in
theorem Clear.raw (h : D.Clear w) : Function.Injective w.1 :=
  fun _ _ he => h (congrArg _ he)

theorem Clear.rank (h : D.Clear w) (i j : I) :
    Labels.rank w.1 i < Labels.rank w.1 j ↔ D.bin (w.1 i) < D.bin (w.1 j) := by
  rw [rank_iff h.raw]
  exact ⟨fun h₀ => (D.mono h₀.le).lt_of_ne (fun he => h₀.ne (congrArg w.1 (h he))),
    fun h₀ => D.mono.reflect_lt h₀⟩

theorem Clear.identify (h : D.Clear w) (hz : D.Clear z) :
    ∃ σ : Equiv.Perm I, ∀ e f, D.bin (w.1 e) = D.bin (z.1 f) → σ e = f := by
  let R := {p : I × I // D.bin (w.1 p.1) = D.bin (z.1 p.2)}
  have h₁ : Function.Injective (fun a : R => a.val.1) :=
    fun a b he => Subtype.ext (Prod.ext he (hz
      (a.property.symm.trans ((congrArg (fun x => D.bin (w.1 x)) he).trans b.property))))
  have h₂ : Function.Injective (fun a : R => a.val.2) :=
    fun a b he => Subtype.ext (Prod.ext (h
      (a.property.trans ((congrArg (fun x => D.bin (z.1 x)) he).trans b.property.symm))) he)
  obtain ⟨σ,hs⟩ := match_names _ _ h₁ h₂
  exact ⟨σ,fun e f he => hs ⟨(e,f),he⟩⟩
end Scope

namespace Model
open Labels Graph
variable {G : Graph} (M : Model G) (D : Scope) (U : ScanLaw G.E Bool)
    {r k s n : ℕ} {v u : G.V} {e f : G.E} {w z : Sample G.E} {P : Paint}


theorem matched_view (hw : D.Clear w) (hz : D.Clear z)
    (h : M.viewAt D r w e = M.viewAt D r z f) :
    ∃ σ : Equiv.Perm G.E, (M.frame D.P).Link r (Labels.rank w.1,e) (Labels.rank z.1,f) σ ∧
      ∀ a ∈ around e r, Labels.rank w.1 a < Labels.rank w.1 e → D.coin (w.2 a) = D.coin (z.2 (σ a)) := by
  obtain ⟨σ,hσ⟩ := hw.identify hz
  let X := M.sceneAt D w (D.bin (w.1 e))
  let Y := M.sceneAt D z (D.bin (z.1 f))
  change M.signal X r e = M.signal Y r f at h
  have he (a b) (ha : M.shade X a = M.shade Y b) :
      D.P.mark (M.w a) = D.P.mark (M.w b) ∧ D.bin (w.1 a) = D.bin (z.1 b) ∧
      (if D.bin (w.1 a) < D.bin (w.1 e) then D.coin (w.2 a)+1 else 0) =
      (if D.bin (z.1 b) < D.bin (z.1 f) then D.coin (z.2 b)+1 else 0) := by
    simp only [X,Y,scene_shade,Scope.tag,pairUp,number_inj.eq_iff,Prod.mk.injEq] at ha
    exact ha
  have hi : M.aligns D.P r e f σ := by
    refine M.signal_map h (fun _ _ h => h) ?_
    intro a _ b hab
    obtain ⟨ha,hb,_⟩ := he _ _ hab
    exact M.shade_index.mpr ⟨ha,hσ _ _ hb⟩
  have hm (a) (ha : a ∈ around e r) : M.shade X a = M.shade Y (σ a) := by
    obtain ⟨b,_,h₀⟩ := M.signal_near h (show r+0 ≤ r by omega) ha
    have hh := (M.signal_iff.mp h₀).1
    rw [hσ a b (he _ _ hh).2.1];exact hh
  refine ⟨σ,⟨hi,?_⟩,?_⟩
  · intro a ha b hb
    exact (hz.rank _ _).trans (by rw [← (he _ _ (hm a ha)).2.1,← (he _ _ (hm b hb)).2.1,
      ← hw.rank])
  intro a ha h₀
  obtain ⟨_,h₁,h₂⟩ := he _ _ (hm a ha)
  have he' := (he _ _ (M.signal_iff.mp h).1).2.1
  rw [← h₁,← he',ite_eq_left ((hw.rank _ _).mp h₀),ite_eq_left ((hw.rank _ _).mp h₀)] at h₂
  exact Nat.succ.inj h₂

def scopeOf (P : Paint) (n : ℕ) : Scope where
  P := P
  bin x := ⌊x*n⌋₊
  mono _ _ h := Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  mb := (measurable_id.mul_const (n:ℝ)).nat_floor
  coin x := number (U.g.tag x)
  mc := U.g.tag_code.meas number

theorem same_lift (hc : (M.frame P).Causal r U.θ)
    (hw : (scopeOf U P n).Clear w) (hz : (scopeOf U P n).Clear z)
    (h : M.viewAt (scopeOf U P n) r w e = M.viewAt (scopeOf U P n) r z f) :
    (U.lift (M.frame P) r hc).p w e = (U.lift (M.frame P) r hc).p z f := by
  obtain ⟨σ,hi,hh⟩ := M.matched_view _ hw hz h
  have h₀ : ScanLaw.Clear ((M.frame P).B r e) w.1 := fun _ _ _ _ h => hw.raw h
  have h₁ : ScanLaw.Clear ((M.frame P).B r f) z.1 := fun _ _ _ _ h => hz.raw h
  simp only [ScanLaw.lift,h₀,h₁,ite_true]
  exact hc hi (fun a ha he => number_inj (hh a ha he).symm)
theorem plan_of_scan (hc : (M.frame P).Causal r U.θ) (n : ℕ) :
    ∃ B : Plan, B.r = r ∧ ∀ w : Sample G.E, (scopeOf U P n).Clear w →
      ∀ e, (M.byView B).p w e = (U.lift (M.frame P) r hc).p w e := by
  let D := scopeOf U P n
  let A := {x : Sample G.E × G.E // D.Clear x.1}
  let key (x : A) := M.viewAt D r x.val.1 x.val.2
  let Z := U.lift (M.frame P) r hc
  let f (x : A) := Z.p x.val.1 x.val.2 true
  have hf (x : A) : f x ∈ U.g.pts := by
    have hh : ScanLaw.Clear ((M.frame P).B r x.val.2) x.val.1.1 :=
      fun _ _ _ _ h => x.property.raw h
    simp only [f,Z,ScanLaw.lift,hh,ite_true]
    simpa [Dist.tail,Dist.E,show ¬(true ≤ false) by decide] using U.mem (Labels.rank x.val.1.1,x.val.2) (U.g.tag ∘ x.val.1.2) true
  let g := Function.extend key f (fun _ => 0)
  have hg (i) : g i ∈ U.g.pts := by
    unfold g Function.extend
    split
    · exact hf _
    exact U.g.zero
  have hg' (x : A) : g (key x) = f x := by
    have hx : ∃ a : A, key a = key x := ⟨x,rfl⟩
    unfold g Function.extend
    rw [dite_eq_left hx]
    exact congrArg (fun p : Dist Bool => p true)
      (M.same_lift U hc hx.choose.property x.property hx.choose_spec)
  let B : Plan := ⟨D,r,g,fun i => U.g.bound _ (hg i),
    U.g.pts.finite_toSet.subset (by rintro _ ⟨i,rfl⟩;exact hg i)⟩
  refine ⟨B,rfl,fun w hw e => ?_⟩
  have ht : (M.byView B).p w e true = Z.p w e true := hg' ⟨(w,e),hw⟩
  have hu := ((M.byView B).p w e).2.2
  have hv := (Z.p w e).2.2
  rw [Fintype.sum_bool] at hu hv
  change _ = Z.p w e
  apply Dist.ext
  rintro (_|_)
  · linarith
  exact ht

theorem clear_eventually (P : Paint) (w : Sample G.E)
    (hw : ∀ i, UnitProb (w.1 i)) (hh : Function.Injective w.1) :
    ∀ᶠ n in atTop, (scopeOf U P n).Clear w := by
  have he (i j) : ∀ᶠ n : ℕ in atTop,
      ⌊w.1 i*n⌋₊ = ⌊w.1 j*n⌋₊ → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hp := abs_pos.mpr (sub_ne_zero.mpr (hh.ne h))
    obtain ⟨n,hn⟩ := exists_nat_gt (1/|w.1 i-w.1 j|)
    filter_upwards [eventually_ge_atTop n] with m hm
    have h₀ := (div_lt_iff₀ hp).mp (hn.trans_le (Nat.cast_le.mpr hm))
    intro he
    have h₁ := Nat.floor_le (mul_nonneg (hw i).1 (Nat.cast_nonneg m))
    have h₂ := Nat.floor_le (mul_nonneg (hw j).1 (Nat.cast_nonneg m))
    have h₃ := Nat.lt_floor_add_one (w.1 i*m)
    have h₄ := Nat.lt_floor_add_one (w.1 j*m)
    rw [he] at h₁ h₃
    rcases le_total (w.1 i) (w.1 j) with ha|ha
    · rw [abs_of_nonpos (sub_nonpos.mpr ha)] at h₀;nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at h₀;nlinarith
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with n hn
  exact fun i j => hn i j

end Model
end
end Bethe

module
public import Bethe.OrderBall

@[expose] public section
namespace Bethe.OrderBall
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

variable {A B : Branch} {x y : Input} {D : Scope} {τ σ : ℝ} {r k : ℕ} {u v : Mark}

/-- Rational thresholds resolve all real marks, including ties,
without any assumptions on their distribution. -/
def rational : ℕ → ℚ := (exists_surjective_nat ℚ).choose

def below (n : ℕ) (x : ℝ) := (range n).filter (fun j => (rational j:ℝ) < x)
def rank (n : ℕ) (x : ℝ) := (below n x).card

theorem below_mono (n : ℕ) : Monotone (below n) := by
  intro x y he i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le he⟩

theorem rank_mono (n : ℕ) : Monotone (rank n) :=
  fun _ _ he => card_le_card (below_mono n he)

theorem mrank (n : ℕ) : Measurable (rank n) :=
  meas_discrete Finset.card (meas_filter (measurable_const (a:=range n))
    fun _ => measurableSet_lt measurable_const measurable_id)

def lens (n : ℕ) : Scope where
  P := ⟨rank n,mrank n,(Set.finite_Iic n).subset (by
    rintro _ ⟨a,rfl⟩;exact (card_le_card (filter_subset _ (range n))).trans_eq (card_range _))⟩
  bin := rank n
  mono := rank_mono n
  mb := mrank n
  coin := rank n
  mc := mrank n

theorem rank_later (h : τ < σ) : ∀ᶠ n in atTop, rank n τ < rank n σ := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn h
  obtain ⟨m,hm⟩ := (exists_surjective_nat ℚ).choose_spec q
  change rational m = q at hm
  filter_upwards [eventually_gt_atTop m] with n hn
  refine card_lt_card ⟨below_mono n h.le,fun h' => ?_⟩
  have hh : m ∈ below n σ := mem_filter.mpr ⟨mem_range.mpr hn,by rwa [hm]⟩
  have h₀ := (mem_filter.mp (h' hh)).2
  rw [hm] at h₀
  exact hq₁.asymm h₀

theorem identify (he : ∃ᶠ n in atTop, rank n τ = rank n σ) : τ = σ := by
  rcases lt_trichotomy τ σ with h|h|h
  · obtain ⟨_,hg,hg'⟩ := (he.and_eventually (rank_later h)).exists
    exact (hg'.ne hg).elim
  · exact h
  obtain ⟨_,hg,hg'⟩ := (he.and_eventually (rank_later h)).exists
  exact (hg'.ne hg.symm).elim

theorem identify_tag (he : ∃ᶠ n in atTop, tag (lens n) τ u = tag (lens n) σ v)
    (ht : τ = σ) : Seen τ u v := by
  subst σ
  have hp := identify (τ:=u.2.1) (σ:=v.2.1) (he.mono fun _ h => tag_bin h)
  refine ⟨identify (he.mono fun _ h => (Prod.mk.inj (number_inj h)).1),hp,fun h => ?_⟩
  refine identify ((he.and_eventually (rank_later h)).mono fun n hn => ?_)
  have ha := (Prod.mk.inj (Prod.mk.inj (number_inj hn.1)).2).2
  change (if rank n u.2.1 < rank n τ then rank n u.2.2 + 1 else 0) =
    (if rank n v.2.1 < rank n τ then rank n v.2.2 + 1 else 0) at ha
  rw [← hp,ite_eq_left hn.2,ite_eq_left hn.2] at ha
  exact Nat.succ.inj ha

theorem identify_branch (h : ∃ᶠ n in atTop, records (lens n) τ r A B) : Match τ r A B := by
  induction r generalizing A B with
  | zero => exact identify h
  | succ r ih =>
    have he := h.mono fun _ h' => records_step.mp h'
    refine ⟨identify (he.mono fun _ q => q.1),?_⟩
    obtain ⟨e,he'⟩ := frequently_exists.mp (he.mono fun _ q => q.2)
    exact ⟨e,fun i => ⟨identify_tag (he'.mono fun _ q => (q i).1) rfl,
      ih (he'.mono fun _ q => (q i).2)⟩⟩

def sequence (r : ℕ) (x : Input) (n : ℕ) := observe (lens n) r x

theorem identify_input (h : sequence r x = sequence r y) : Same r x y := by
  have he (n : ℕ) := observe_iff.mp (show observe (lens n) r x = observe (lens n) r y
    from congrFun h n)
  have hc : x.1.2.1 = y.1.2.1 := identify (Eventually.of_forall fun n => tag_bin (he n).1).frequently
  refine ⟨identify_tag (Eventually.of_forall fun n => (he n).1).frequently hc,?_⟩
  have hh : ∃ᶠ n in atTop, Both (records (lens n) x.1.2.1 r) x y :=
    (Eventually.of_forall fun n => (he n).2).frequently
  unfold Both at hh
  rcases frequently_or_distrib.mp hh with g|g
  · exact .inl ⟨identify_branch (g.mono fun _ hg => hg.1),identify_branch (g.mono fun _ hg => hg.2)⟩
  exact .inr ⟨identify_branch (g.mono fun _ hg => hg.1),identify_branch (g.mono fun _ hg => hg.2)⟩

end
end Bethe.OrderBall

module
public import OnePool.PotentialGap

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)

local notation "I" => Set.Icc (0:ℝ) 1
open Envelope

variable {P} {W : ℝ → Rate Bool}

/-- The onset-of-positivity definition and the energy-gap definition
agree, including the case of equality with the stability threshold. -/
theorem Path.potential_gap (g : Path P W) :
    potential I (fun h x => P.bethe (fun _ => W h) x / log 2) = ↑(crossing P W) := by
  let T := (fun h : ℝ => (h : WithTop ℝ)) '' {h ∈ I | active P (W h)}
  have hm : (1 : WithTop ℝ) ∈ T := ⟨1,⟨by simp,g.end_active⟩,by simp⟩
  have hb : BddBelow T := by
    refine ⟨(0:ℝ),?_⟩
    rintro _ ⟨h,hh,rfl⟩
    exact WithTop.coe_le_coe.mpr hh.1.1
  have he (h : ℝ) : (∃ x, 0 < P.bethe (fun _ => W h) x / log 2) ↔ active P (W h) := by
    simp only [active,div_pos_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))]
  simp only [Envelope.potential,Envelope.threshold,he]
  change sInf T = _
  apply le_antisymm
  · have hi : sInf T ≤ (1 : WithTop ℝ) := csInf_le hb hm
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hi)
    have hs' : s ≤ 1 := WithTop.coe_le_coe.mp (by simpa [hs])
    rw [← hs,WithTop.coe_le_coe]
    by_contra! hlt
    obtain ⟨u,hu,hv⟩ := exists_between hlt
    have hu' : u ∈ I := ⟨(Path.gap_mem W P).1.trans hu.le,hv.le.trans hs'⟩
    have hmem : (u : WithTop ℝ) ∈ T := ⟨u,⟨hu',g.is_active hu' hu⟩,rfl⟩
    exact hv.not_ge (WithTop.coe_le_coe.mp (hs.trans_le (csInf_le hb hmem)))
  · apply le_csInf ⟨1,hm⟩
    rintro _ ⟨h,⟨hh,hp⟩,rfl⟩
    exact WithTop.coe_le_coe.mpr (g.gap_le hh hp)

/-- Definition 20 in edge coordinates. Here h_j is in nats. -/
def siteCheck (P : Scheme A R) (L : Rate Bool) (x : Belief) :=
  (P.mean * P.ρ.E (fun r => parityEntropy x (P.j r + 1)/(P.j r + 1:ℝ) +
    parityEntropy x (P.j r) - parityEntropy x (P.j r + 1)) -
    P.sites (fun _ => L) x) / log 2

theorem kymp_normalization (P : Scheme A R) (L : Rate Bool) (x : Belief) :
    siteCheck P L x = U P L x := by
  unfold siteCheck U Scheme.bethe Scheme.adjust
  have he (r : R) : parityEntropy x (P.j r + 1)/(P.j r + 1:ℝ) +
    parityEntropy x (P.j r) - parityEntropy x (P.j r+1) =
    (-1) * (OnePool.correction x (P.j r + 1) / (P.j r + 1:ℝ)) := by
    rw [OnePool.correction,Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  simp_rw [he,Selection.Dist.left]
  ring


/- Only the external consequences of KYMP 44 and 47 for BP are
inputs. The single-system statements above are independent of them.
The chain has 2N variable sections and window width w. -/
namespace Coupled
abbrev Profile := (N w : ℕ) → ℝ → Fin (2*N+w-1) → Belief

def success (u : Profile) (N w : ℕ) (h : ℝ) :=
  ∀ i, u N w h i = perfect

def bp (u : Profile) (N w : ℕ) : ℝ :=
  sSup {h ∈ I | success u N w h}

def KYMP44 (P : Scheme A R) (W : ℝ → Rate Bool) (u : Profile) :=
  ∀ h ∈ I, h < crossing P W →
    ∀ᶠ w in atTop, ∀ N > 0, success u N w h

def KYMP47 (P : Scheme A R) (W : ℝ → Rate Bool) (u : Profile) :=
  crossing P W < stability P W → ∀ h ∈ I, crossing P W < h →
    ∀ w > 0, ∀ᶠ N in atTop, ¬ success u N w h

def Ordered (u : Profile) : Prop :=
  ∀ N w, ∀ h ∈ I, ∀ s ∈ I, h ≤ s → success u N w s → success u N w h

theorem saturation (g : Path P W) (u : Profile) (mono : Ordered u)
    (sat : KYMP44 P W u) (conv : KYMP47 P W u)
    (stable : crossing P W < stability P W)
    {E : ℝ → ℕ → ℝ}
    (map : onset I E = Envelope.potential I (fun h x => P.bethe (fun _ => W h) x / log 2)) :
    onset I E = ↑(crossing P W) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ N in atTop, |bp u N w - crossing P W| < ε := by
  refine ⟨map.trans g.potential_gap,?_⟩
  intro ε he
  let c := crossing P W
  have hc : c ∈ I := Path.gap_mem W P
  have lower : ∀ᶠ w in atTop, ∀ N > 0, c - ε < bp u N w := by
    by_cases h : c - ε < 0
    · exact Eventually.of_forall fun _ _ _ =>
        h.trans_le (Real.sSup_nonneg fun _ ha => ha.1.1)
    obtain ⟨s,h₁,h₂⟩ := exists_between (sub_lt_self c he)
    have hm : s ∈ I := ⟨(le_of_not_gt h).trans h₁.le,h₂.le.trans hc.2⟩
    filter_upwards [sat s hm h₂] with w hw
    intro N hN
    exact h₁.trans_le (le_csSup ⟨1,fun _ ha => ha.1.2⟩ ⟨hm,hw N hN⟩)
  filter_upwards [lower,eventually_gt_atTop 0] with w hw hw'
  have upper : ∀ᶠ N in atTop, bp u N w < c + ε := by
    by_cases h : 1 < c + ε
    · exact Eventually.of_forall fun N =>
        (Real.sSup_le (s:={h ∈ I | success u N w h}) (fun _ ha => ha.1.2) zero_le_one).trans_lt h
    obtain ⟨s,h₁,h₂⟩ := exists_between (lt_add_of_pos_right c he)
    have hm : s ∈ I := ⟨hc.1.trans h₁.le,h₂.le.trans (le_of_not_gt h)⟩
    filter_upwards [conv stable s hm h₁ w hw'] with N hN
    refine lt_of_le_of_lt (Real.sSup_le ?_ hm.1) h₂
    exact fun t ht => le_of_not_gt fun hst => hN (mono N w s hm t ht.1 hst.le ht.2)
  filter_upwards [upper,eventually_gt_atTop 0] with N hN hN'
  rw [abs_lt]
  change -ε < bp u N w - c ∧ bp u N w - c < ε
  constructor <;> linarith [hw N hN']
end Coupled
end Stability
end Codes.Density

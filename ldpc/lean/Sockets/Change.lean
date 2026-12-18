module
public import Sockets.Noise

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}
variable {I T : Type} {f g : (S → ℝ) → ℝ}

variable [Fintype S] {p q : Dist S} {c C : ℝ}

/-- Conditional expected log evidence as tested against a function of the truth. -/
def paired (L : Rate S) (p : Dist S) (g : S → ℝ) :=
  p.E fun z => g z * condLog L p z

/-- Root-mean-square stability in every independent observation context.
    The dual form composes linearly both in products and in observed mixtures. -/
structure Change (L K : Rate S) (C : ℝ) : Prop where
  bound : ∀ {d : ℝ} {M : Rate S}, Block M d → ∀ (p : Dist S) (g : S → ℝ),
    |paired (M ⋆ₛ L) p g - paired (M ⋆ₛ K) p g| ≤ √(p.E fun z => g z ^ 2) * C

theorem Block.delete_sq (r : Block L a) (s : Block K b) (p : Dist S) :
    p.E (fun z => (condLog (L ⋆ₛ K) p z - condLog L p z)^2) ≤ (2*b)^2 := by
  let G (z : S) (u : S → ℝ) :=
    givenAt K z fun v => (evidence p (u*v) - evidence p u)^2
  have he (z) : (condLog (L ⋆ₛ K) p z - condLog L p z)^2 ≤ givenAt L z (G z) := by
    rw [condLog,given_times s,condLog,← (r.given z).sub]
    refine ((r.given z).jensen _).trans ((r.given z).mono fun u => ?_)
    have hh := (s.given z).jensen (fun v => evidence p (u*v) - evidence p u)
    rwa [(s.given z).sub,(s.given z).const] at hh
  refine (p.mono he).trans ?_
  rw [r.reverse p G]
  have hx (u) : (revise p u).E (fun z => G z u) =
      planted (revise p u) K (fun v => (evidence p (u*v) - evidence p u)^2) :=
    (s.condition _ _).symm
  simp only [hx]
  rw [r.iterated s p (fun x y => (y-x)^2)]
  simp only [add_sub_cancel_left]
  exact ((r.plant p).mono (g := fun _ => (2*b)^2) fun _ => s.log_moment _).trans_eq
    ((r.plant p).const _)

theorem Change.erase (s : Block K b) : Change K skipObs (2*b) := by
  constructor
  intro d L r p g
  rw [together_skip,paired,paired,← p.sub]
  simp only [← mul_sub]
  exact (atoms p).prod_bound (mul_nonneg (by norm_num) s.nn) (r.delete_sq s p) g

theorem Change.refl (L : Rate S) : Change L L 0 :=
  ⟨fun _ _ _ => by simp⟩

theorem Change.symm (h : Change L K a) : Change K L a := by
  constructor
  intro _ _ r p g
  rw [abs_sub_comm]
  exact h.bound r p g

theorem Change.raise (h : Change L K a) (ha : a ≤ b) : Change L K b := by
  constructor
  intro _ _ r p g
  exact (h.bound r p g).trans (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _))

theorem Change.trans (h : Change L K a) (r : Change K M b) : Change L M (a+b) := by
  constructor
  intro _ _ v p g
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (h.bound v p g) (r.bound v p g))

theorem change_block (h : Block L b) (r : Block K b) : Change L K (4*b) := by
  rw [show 4*b = 2*b + 2*b by ring]
  exact (Change.erase h).trans (Change.erase r).symm

theorem Change.pre (h : Change L K a) (r : Block M b) : Change (M ⋆ₛ L) (M ⋆ₛ K) a := by
  constructor
  intro _ _ v p g
  rw [← together_assoc,← together_assoc]
  exact h.bound (v.times r) p g

theorem Change.times {e l : ℝ} (h : Change L K a) (r : Change M N b)
    (u : Block L d) (v : Block K e) (w : Block M l) :
    Change (L ⋆ₛ M) (K ⋆ₛ N) (a+b) := by
  refine Change.trans ?_ (r.pre v)
  rw [u.exchange w,v.exchange w]
  exact h.pre w

theorem Change.sq (h : Change L K a) (p : Dist S) :
    p.E (fun z => (condLog L p z - condLog K p z)^2) ≤ a^2 := by
  refine (atoms p).from_prod ?_
  intro g
  have he := h.bound (blank (b := 1) le_rfl) p g
  rw [skip_together,skip_together,paired,paired,← p.sub] at he
  simp only [mul_sub]
  exact he

theorem Change.gain (h : Change L K a) (r : Block L b) (s : Block K d) (p : Dist S) :
    |Selection.gain L p - Selection.gain K p| ≤ a := by
  have he := h.bound (blank (b := 1) le_rfl) p (fun _ => 1)
  simpa only [skip_together,paired,one_mul,one_pow,p.const,Real.sqrt_one,
    r.avg_log p,s.avg_log p] using he

theorem paired_pick [Fintype I] (r : Block M d) (u : Dist I) (V : I → Rate S)
    (p : Dist S) (g : S → ℝ) :
    paired (M ⋆ₛ pick u V) p g = u.E fun i => paired (M ⋆ₛ V i) p g := by
  unfold paired
  rw [p.swap u (fun z i => g z * condLog (M ⋆ₛ V i) p z) |>.symm]
  refine p.eq fun z => ?_
  rw [u.left]
  unfold condLog givenAt together pick
  exact congrArg (g z * ·) (r.atom.commute u (fun x i => V i fun v =>
    (x*v) z * evidence p (x*v)))

theorem change_pick [Fintype I] (p : Dist I) {U V : I → Rate S} {c : I → ℝ}
    (h : ∀ i, Change (U i) (V i) (c i)) :
    Change (pick p U) (pick p V) (p.E c) := by
  constructor
  intro _ _ r q g
  rw [paired_pick r,paired_pick r,← p.sub,← p.left]
  exact (p.abs_le _).trans (p.mono fun i => (h i).bound r q g)
end
end Sockets


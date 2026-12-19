module
public import ModuleSAT.Consistency

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}

theorem compact_penalty {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f r : X → ℝ} (hf : Continuous f) (hr : Continuous r) (hn : ∀ x, 0 ≤ r x)
    (h : ∀ x, r x = 0 → f x < a) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x, f x ≤ a + b * r x := by
  let K := {x | a ≤ f x}
  have hk : IsCompact K := (isClosed_le continuous_const hf).isCompact
  by_cases he : K.Nonempty
  · have hh (x : X) (hx : x ∈ K) : 0 < r x :=
      (hn x).lt_of_ne (by intro hz; exact (h x hz.symm).not_ge hx)
    obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn he
      ((hf.sub continuous_const).continuousOn.div hr.continuousOn (fun y hy => (hh y hy).ne'))
      (f := fun y => (f y - a) / r y)
    have hpos := div_nonneg (sub_nonneg.mpr (show a ≤ f x from hx)) (hn x)
    refine ⟨_,hpos,fun y => ?_⟩
    rcases le_total (f y) a with hy|hy
    · exact hy.trans (le_add_of_nonneg_right (mul_nonneg hpos (hn _)))
    have he := (div_le_iff₀ (hh y hy)).mp (show (f y-a)/r y ≤ (f x-a)/r x from hm hy)
    linarith
  refine ⟨0,le_rfl,fun x => ?_⟩
  rw [zero_mul,add_zero]
  exact le_of_not_ge (fun hx => he ⟨x,hx⟩)

def localScore (w : Marks G F k) (t : ℝ) (μ : Law G) :=
  localSize μ + t * (react w μ - gain w μ)

theorem localScore_ct (w : Marks G F k) (t : ℝ) : Continuous (localScore w t) :=
  (Dist.E_ct hsize).add (((charge_ct (inbox_ct w) bill_ct).sub (gain_ct w)).const_mul t)

theorem localScore_le (ht : 0 ≤ t) (h : residual w t μ = 0) :
    localScore w t μ ≤ best w t 0 := by
  have he := residual_fixed ht h
  have hm := best_bound ht le_rfl he
  rw [score,he] at hm
  exact hm

theorem score_ceiling (w : Marks G F k) (h : Density M t) (hd : Thin D)
    (ha : best w t 0 < a) :
    ∀ᶠ n in atTop, view w n (M n) (D n) (localScore w t) < a := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  obtain ⟨c,_,hc⟩ := compact_penalty (localScore_ct w t) (residual_ct w t)
    (residual_nn w t) (fun _ hz => lt_of_le_of_lt (localScore_le h.nonneg hz) hb)
  have he := (residual_limit w h hd).left c
  unfold Vanishes at he
  filter_upwards [eventually_gt_atTop 0,he.eventually_lt_const (sub_pos.mpr hb')] with n hn hu
  let : NeZero n := ⟨hn.ne'⟩
  rw [view_eq] at hu ⊢
  have hh := (yard w n (M n) (D n)).mono (fun L => hc (empirical L))
  rw [Dist.add,Dist.left,Dist.const] at hh
  linarith

theorem view_size (w : Marks G F k) (n m d : ℕ) (hf : Tame f a) :
    |view w n m d f| ≤ a := by
  rw [view]
  split
  · exact Dist.abs_bound _ fun _ => hf.size _
  exact hf.size _

theorem Vanishes.bdd (h : Vanishes u') (hb : ∀ᶠ n in atTop, |v' n| ≤ b) :
    Vanishes (fun n => u' n * v' n) := by
  have hg : Vanishes (fun n => |u' n|) := (tendsto_zero_iff_abs_tendsto_zero _).mp h
  apply (hg.right b).bound
  filter_upwards [hb] with n hn
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

theorem volume_change (w : Marks G F k) (h : Density M t) (hd : Thin D) :
    Vanishes (fun n => volume w (n+1) (M n) (D n) - volume w n (M n) (D n) -
      t * view w n (M n) (D n) (gain w) - view w n (M n) (D n) (localScore w t)) := by
  have he : Vanishes (fun n => volume w (n+1) (M n) (D n) - volume w n (M n) (D n) -
      view w (n+1) (M n) (D n) localSize -
      M n * qn n * view w n (M n) (D n) (react w)) := by
    refine ((rank_vanish G F k h hd).add ((hd.q.right (log (Nat.card G))).left 2)).bound ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    simpa only [mul_assoc] using cavity_volume (n := n) w (M n) (D n)
  have hm : Vanishes (fun n => M n * qn n - t) := by
    rw [Vanishes];simpa only [sub_self] using h.q.sub_const t
  refine ((he.add (view_change w h hd local_tame)).add
    (hm.bdd (Eventually.of_forall fun n => view_size w n (M n) (D n) (react_tame w)))).congr ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  simp only [view_eq,localScore,Dist.add,Dist.sub,Dist.left]
  ring

end
end ModuleSAT


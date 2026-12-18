module
public import Incidence.Affine
public import Incidence.BECMessage
public import Incidence.Restricted

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.Affine


open Codes.Density

theorem scalar_or_fair {X : Type} [Fintype X] (q : Selection.Dist X)
    {r : Diff X} (hr : ∀ x y, Function.Involutive (r x y)) (u : X → Bool)
    (hu : ∀ x y z, u (r x y z) = tri (u x) (u y) (u z)) (h : Flat r q) :
    mag (q.image u) = 0 ∨ |mag (q.image u)| = 1 := by
  rw [mag,Selection.Dist.image_E]
  by_cases ht : ∃ x y, q x ≠ 0 ∧ q y ≠ 0 ∧ u x ≠ u y
  · left
    obtain ⟨x,y,hx,hy,hxy⟩ := ht
    let e := (hr x y).toPerm
    let f := fun z => q z * bit (u z)
    have hh (z) : f (e z) = -f z := by
      change q (r x y z) * bit (u (r x y z)) = -(q z * bit (u z))
      rw [h.2 x y hx hy,hu]
      have he : (u x ^^ u y) = true := by
        generalize u x = i, u y = j at *
        cases i <;> cases j <;> simp_all
      rw [tri,he]
      cases u z <;> simp [bit]
    have he := Equiv.sum_comp e f
    simp_rw [hh,sum_neg_distrib] at he
    change (∑ z, f z) = 0
    linarith
  right
  have hh : ∃ x, q x ≠ 0 := by
    by_contra! h0
    simpa [h0] using q.one
  obtain ⟨x,hx⟩ := hh
  suffices hh : q.E (fun z => bit (u z)) = bit (u x) by rw [hh,abs_bit]
  refine Eq.trans ?_ (q.const (bit (u x)))
  apply sum_congr rfl
  intro z _
  by_cases hz : q z = 0
  · simp [hz]
  dsimp only
  rw [show u z = u x from by_contra fun hne => ht ⟨z,x,hz,hx,hne⟩]

theorem flat_posterior {X : Type} [Fintype X] (q : Selection.Dist X)
    (hq : ∀ x y, q x = q y) {r : Diff X} {u : X → ℝ} (h : Flat r u)
    (hp : 0 < total ((q : X → ℝ)*u)) :
    Flat r (posterior q ((q : X → ℝ)*u)) := by
  have hn := mul_nonneg q.nn h.1
  refine ⟨(posterior _ _).nn,fun x y hx hy z => ?_⟩
  have hv (t) (ht : posterior q ((q : X → ℝ)*u) t ≠ 0) : u t ≠ 0 := by
    intro he
    exact ht (by rw [post_apply _ hn hp,Pi.mul_apply,he,mul_zero,zero_div])
  rw [post_apply _ hn hp,post_apply _ hn hp,Pi.mul_apply,hq _ z,Pi.mul_apply,
    h.2 x y (hv _ hx) (hv _ hy)]

/-- Closed even-moment condition. Fair barycentres are not imposed on empirical
distributions. They will be automatic for the selected fixed law. -/
def corners (k : ℕ) := {x : Fin k → Belief | ∀ i j, OnePool.moment (x i) j = OnePool.moment (x i) 0}

theorem closed (k : ℕ) : IsClosed (corners k) := by
  simp only [corners,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((moment_ct j).comp (continuous_apply i)) ((moment_ct 0).comp (continuous_apply i))
variable {Y : Type} [DecidableEq Y] {k d m n : ℕ}
    (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
    (p : Fin d → Erasure.Probability)

theorem supported (A : Sheet Bool k n) (hA : (free A).Nonempty)
    (e : Design n tag) (q : Selection.Dist (Words n d))
    (h : Flat (vec (vec tri d) n) q) :
    population (MET.graph v w tag (channel p)).model hA e q ∈ corners k := by
  let M := (MET.graph v w tag (channel p)).model
  intro i j
  rw [OnePool.moment,OnePool.moment,population_av _ _ _ _ _ (mon_ct _),
    population_av _ _ _ _ _ (mon_ct _)]
  refine (target tag hA i).eq fun a => ?_
  have hi (x y : Words n d) : Function.Involutive (vec (vec tri d) n x y) :=
    fun z => funext fun l => funext fun u => by
      simp only [vec,tri]; cases x l u <;> cases y l u <;> cases z l u <;> rfl
  let t := wire M (e.val a)
  have he : mag (q.image t) = 0 ∨ |mag (q.image t)| = 1 :=
    scalar_or_fair q hi t (fun _ _ _ => rfl) h
  change mon j (mag (q.image t)) = mon 0 (mag (q.image t))
  rcases he with hz|ho
  · simp [mon,hz]
  simp only [mon,pow_mul,← sq_abs (mag (q.image t)),ho,one_pow]


omit [DecidableEq Y] in
theorem good : (MET.graph v w tag (channel p)).Good 3 := by
  refine ⟨by norm_num,fun i => ?_,fun _ => (hard_block _).wider (by norm_num),?_⟩
  · exact (local_block (Erasure.bec (p i).property)).wider (by norm_num)
  exact localized w (fun _ => Selection.Dist.uniform Unit) (fun _ _ => 1)

theorem restricted : Restricted (MET.graph v w tag (channel p)).model tag (corners k) := by
  intro n _ I hA N _ f hf hpos
  let M := (MET.graph v w tag (channel p)).model
  let A := cold Bool k I
  let q := iid M.prior n
  apply (wireLaw n tag).nonneg
  intro e
  let F (z) := f (population M hA e z)
  have hc : Continuous F := hf.comp (population_ct M hA e)
  unfold netLaw scattered
  rw [av_gridLaw _ _ _ hc]
  apply grid_nonneg
  intro j _
  have l := (good v w tag p).ready
  have hn := (l.net (legal_cold I l.ge) e).pin j
  erw [hn.out_test q hc]
  refine le_trans (b:=pinsAt (network M A e) j (fun u =>
    max 0 (weighted q F ((q : Words n d → ℝ)*u)))) ?_ ?_
  · exact hn.pos (fun _ _ => le_max_left _ _)
  exact Eq.ge ((pinned v w tag p I e j) _ (fun u =>
    max 0 (weighted q F ((q : Words n d → ℝ)*u))) (fun u hu => by
    have hh := mul_nonneg q.nn hu.1
    refine (max_eq_right ?_).symm
    rw [weighted_eq q F hh]
    rcases (total_nn hh).eq_or_lt with he|he
    · simp [← he]
    apply mul_nonneg he.le
    exact hpos _ (supported v w tag p A hA e _
      (flat_posterior q (MET.iid_uniform v w tag (channel p)) hu he))))
end Codes.Affine

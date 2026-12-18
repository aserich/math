module
public import Selection.CenterNear

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p : Dist S} {L : Rate S} {e : S → S} {b : ℝ}

theorem image_expect (h : p.image e = p) (f : S → ℝ) :
    p.E (f ∘ e) = p.E f := (p.image_E e f).symm.trans (by rw [h])

theorem image_post (h : p.image e = p) {v : S → ℝ} (hv : 0 ≤ v) (hp : 0 < p.E v) :
    (postAt p e v).image e = posterior p ((p : S → ℝ) * v) := by
  apply Dist.ext_E
  intro f
  apply mul_left_cancel₀ hp.ne'
  rw [Dist.image_E,post_E_mul _ hv]
  conv_lhs => lhs;rw [← image_expect h v]
  exact (lik_post_E p e hv (f ∘ e)).trans (image_expect h (fun x => v x * f x))

theorem image_test (h : p.image e = p) {v : S → ℝ} (hv : 0 ≤ v) (f : Dist S → ℝ) :
    readTest p e (fun x => f (x.image e)) v = readTest p id f v := by
  rw [readTest_eq _ _ _ hv,readTest_eq _ _ _ hv]
  have hl : lik p e v = p.E v := image_expect h _
  rw [hl]
  change p.E v * _ = p.E v * f (posterior p ((p : S → ℝ) * v))
  rcases (p.nonneg hv).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  rw [image_post h hv he]

theorem invariant_update (r : Valid L b) (h : p.image e = p) (hl : pull L e = L)
    {f : Dist S → ℝ} (hf : Continuous f) :
    av (update p L) (fun x => f (x.image e)) = av (update p L) f := by
  have hc : Continuous fun x : Dist S => f (x.image e) := hf.comp (Dist.image_ct e)
  have he := ref_update r p e hc
  rw [hl] at he
  rw [he]
  refine Eq.trans ?_ (ref_update r p id hf).symm
  exact r.observe_eq (test_growth p e hc) (test_growth p id hf) zero_le_one
    fun _ hv => image_test h hv f

section
variable {Q : Type} {n k : ℕ}

def shiftSites (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Config Q n) where
  toFun z := z ∘ τ
  invFun z := z ∘ τ.symm
  left_inv z := funext fun _ => congrArg z (τ.apply_symm_apply _)
  right_inv z := funext fun _ => congrArg z (τ.symm_apply_apply _)

def shiftLinks (τ : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Links n k) where
  toFun w := τ ∘ w
  invFun w := τ.symm ∘ w
  left_inv _ := funext fun _ => τ.symm_apply_apply _
  right_inv _ := funext fun _ => τ.apply_symm_apply _

theorem shift_graph (τ : Equiv.Perm (Fin n)) (W : Config Q k → ℝ) (t : ℝ) :
    pull (graphRate W t) (shiftSites τ) = graphRate W t := by
  funext f
  rw [pull_apply,graphRate,graphRate]
  exact congrArg (_ * ·) (Equiv.sum_comp (shiftLinks τ k) (fun i => f (tupleTest W i)))

theorem shift_sites (τ : Equiv.Perm (Fin n)) (K : Rate Q) :
    pull (sites n K) (shiftSites τ) = sites n K := by
  funext f
  rw [pull_apply,sites_apply,sites_apply]
  exact Equiv.sum_comp τ (fun i => K fun v => f (liftSite i v))

theorem shift_full (τ : Equiv.Perm (Fin n)) (W : Config Q k → ℝ) (t : ℝ) (K : Rate Q) :
    pull (full n W t K) (shiftSites τ) = full n W t K := by
  rw [full,pull_add,shift_graph,shift_sites]

variable [Fintype Q]

theorem shift_prior (τ : Equiv.Perm (Fin n)) (p : Dist Q) :
    (iid p n).image (shiftSites τ) = iid p n := by
  apply Dist.ext_E
  intro f
  rw [Dist.image_E,Dist.E,Dist.E]
  have he (z : Config Q n) : iid p n (shiftSites τ z) = iid p n z := Equiv.prod_comp τ (fun i => p (z i))
  refine (sum_congr rfl fun z _ => congrArg (· * f (shiftSites τ z)) (he z).symm).trans ?_
  exact Equiv.sum_comp (shiftSites (Q := Q) τ) (fun z => iid p n z * f z)

theorem shift_marg (τ : Equiv.Perm (Fin n)) (q : Dist (Config Q n)) (i : Fin n) :
    marg (q.image (shiftSites τ)) i = marg q (τ i) := q.image_comp _ _

variable [NeZero n]

theorem shift_empirical (τ : Equiv.Perm (Fin n)) (q : Dist (Config Q n)) :
    empirical (q.image (shiftSites τ)) = empirical q := by
  apply av_ext
  intro f hf
  rw [empirical_test _ hf,empirical_test _ hf]
  simp only [shift_marg]
  exact Dist.uniform_comp τ (fun i => f (marg q i))

theorem shift_inspect {Ψ : Statistic Q} (h : Continuous Ψ) (p : Dist Q)
    {t a : ℝ} {K : Rate Q} {W : Config Q k → ℝ} (H : Window W a b)
    (ht : 0 ≤ t) (l : Valid K b) (i j : Fin n) :
    av (ensemble p n W t K) (inspect Ψ i) = av (ensemble p n W t K) (inspect Ψ j) := by
  let τ := Equiv.swap j i
  have he := invariant_update (full_valid l H.bound ht) (shift_prior τ p)
    (shift_full τ W t K) (inspect_ct h j)
  have hu : (fun q : Dist (Config Q n) => inspect Ψ j (q.image (shiftSites τ))) = inspect Ψ i := by
    funext q
    rw [inspect,shift_empirical,shift_marg,show τ j = i from Equiv.swap_apply_left _ _]
    rfl
  rw [hu] at he
  exact he

theorem Centered.cancel {Ψ : Statistic Q} (g : Centered Ψ) (p : Dist Q)
    {t a : ℝ} {K : Rate Q} {W : Config Q k → ℝ} (H : Window W a b)
    (ht : 0 ≤ t) (l : Valid K b) (i : Fin n) :
    av (ensemble p n W t K) (inspect Ψ i) = 0 := by
  let ρ := ensemble p n W t K
  have hu (q : Dist (Config Q n)) : (uni n).E (fun j => inspect Ψ j q) = 0 :=
    (empirical_test q (atLaw_ct g.ct (empirical q))).symm.trans (g.zero _)
  have he := (av_reg ρ).average (uni n) (w := inspect Ψ) (inspect_ct g.ct)
  simp only [hu,av_const] at he
  exact ((uni n).const _).symm.trans (((uni n).eq fun j =>
    shift_inspect g.ct p H ht l i j).trans he.symm)
end

end
end Selection


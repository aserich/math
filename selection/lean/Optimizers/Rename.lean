module
public import Optimizers.Countable

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

def rename (n : ℕ) (e : Equiv.Perm Q) : Equiv.Perm (Config Q n) where
  toFun z := e ∘ z
  invFun z := e.symm ∘ z
  left_inv _ := funext fun _ => e.symm_apply_apply _
  right_inv _ := funext fun _ => e.apply_symm_apply _

def Exchangeable (W : Config Q k → ℝ) :=
  ∀ (e : Equiv.Perm Q) (z : Config Q k), W (e ∘ z) = W z

omit [Fintype Q] in
theorem rename_graph (e : Equiv.Perm Q) (h : Exchangeable W) (t : ℝ) (n : ℕ) :
    pull (graphRate W t) (rename n e) = graphRate W t := by
  funext f
  rw [pull_apply,graphRate,graphRate]
  refine congrArg (_ * ·) (sum_congr rfl fun i _ => congrArg f ?_)
  exact funext fun z => h e (z ∘ i)

omit [Fintype Q] in
theorem rename_sites (e : Equiv.Perm Q) (v : Q → ℝ) (s : ℝ) (n : ℕ) :
    pull (sites n (s • point v)) (rename n e) = sites n (s • point (v ∘ e)) := by
  funext f
  rw [pull_apply,sites_apply,sites_apply]
  rfl

variable [Nonempty Q]

theorem rename_prior (e : Equiv.Perm Q) (n : ℕ) :
    (iid (Dist.uniform Q) n).image (rename n e) = iid (Dist.uniform Q) n := by
  apply Dist.ext_E
  intro f
  rw [Dist.image_E,Dist.E,Dist.E]
  exact Equiv.sum_comp (rename n e) (fun z => iid (Dist.uniform Q) n z * f z)

theorem graph_permutation (H : Window W a b) (ht : 0 ≤ T) (hs : 0 ≤ s)
    (h : Exchangeable W) (e : Equiv.Perm Q) (hv : v ∈ box Q a b) (n : ℕ) [NeZero n] :
    free (Dist.uniform Q) n W T (s • point (v ∘ e)) = free (Dist.uniform Q) n W T (s • point v) := by
  have l := (Valid.point H.one (larger H.pos.le hv)).scale hs
  have hu := (full_valid l H.bound ht).pull_cost (rename n e) (iid (Dist.uniform Q) n)
  rw [rename_prior,full,pull_add,rename_graph e h,rename_sites] at hu
  exact hu


theorem probe_orbit (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (h : Exchangeable W) (ho : Optimum (Dist.uniform Q) W T 0 opt)
    (hm : Chosen (Dist.uniform Q) W T a b opt μ) (e : Equiv.Perm Q)
    (hv : v ∈ box Q a b) : probe μ (v ∘ e) ≤ probe μ v := by
  have l := Valid.point H.one (larger H.pos.le hv)
  obtain ⟨ν,hν,hg⟩ := thin_limit l H.bound ht ho
  refine le_trans (b:=probe ν v) ?_ (hm.2 ν hν v hv)
  apply hg
  intro s hs r hr
  by_contra! hlt
  let d := (opt+s * probe μ (v ∘ e)-r)/2
  have hd : 0 < d := by unfold d; linarith
  have hw : v ∘ e ∈ box Q a b := fun i => hv _
  have hx := gain_one H hk ht hs.le hw hm.1 hd
  obtain ⟨n,⟨h₁,h₂⟩,hn⟩ := ((hx.and (finite_upper (l.scale hs.le) H hk ht hr hd)).and
    (eventually_gt_atTop 0)).exists
  let : NeZero n := ⟨hn.ne'⟩
  rw [graph_permutation H ht hs.le h e hv] at h₁
  unfold d at h₁ h₂
  linarith

theorem probe_orbit_eq (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (h : Exchangeable W) (ho : Optimum (Dist.uniform Q) W T 0 opt)
    (hm : Chosen (Dist.uniform Q) W T a b opt μ) (e : Equiv.Perm Q)
    (hv : v ∈ box Q a b) : probe μ (v ∘ e) = probe μ v := by
  refine le_antisymm (probe_orbit H hk ht h ho hm e hv) ?_
  have hi := probe_orbit H hk ht h ho hm e.symm (v:=v ∘ e) (fun i => hv _)
  rwa [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at hi
end
end Selection.Optimizers

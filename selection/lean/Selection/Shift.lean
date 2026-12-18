module
public import Selection.Mesh

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

theorem probe_range (hv : v ∈ box Q 0 b) (μ : Trial Q) (hc : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) :
    probe μ v ∈ Set.Icc 0 C := by
  refine ⟨(av_mean μ).pos (ridge_p _) (fun p _ => phi_nn (p.bounds hv).1),?_⟩
  exact (av_mono μ (ridge_p v) continuous_const (fun p => hc _ (p.bounds hv))).trans_eq
    (av_const _ C)

omit [Fintype Q] in
theorem Window.nn_box (H : Window W a b) (hv : v ∈ box Q a b) : v ∈ box Q 0 b :=
  fun i => ⟨H.pos.le.trans (hv i).1,(hv i).2⟩

theorem Window.exposure_marked (H : Window W a b) (k : Marked K a b)
    (hh : 0 ≤ h) (N j : ℕ) : Marked (exposure K N h j) a b :=
  ((pins_marked Q H.left H.high).plus k).scale (dose_nn N hh j)

theorem exposure_mass [NeZero N] (k : Valid K b) (hh : 0 ≤ h) (j : ℕ) (hj : j ≤ N) :
    mass (exposure K N h j) ≤ h * (Fintype.card Q + mass K) := by
  rw [exposure,mass_smul,mass_add,pins_mass]
  exact mul_le_mul_of_nonneg_right (dose_le hh hj) (add_nonneg (by positivity) k.mass_nn)

theorem Mesh.shift (g : Mesh V a b ε) (H : Window W a b) (j : J) (hh : 0 ≤ h)
    (m n : ℕ) [NeZero n] (i : ℕ) (R : Rate (Config Q n)) :
    ∃ U : Rate (Config Q n), Valid U b ∧
    pinned R (netRate V) (m*n) h (i+n) =
      pinned R (netRate V) (m*n) h i + (h / m) • sites n (point (V j)) + U := by
  obtain ⟨K,hK,he⟩ := g.rest H.pos.le H.one j
  let F := pins Q + K
  have hf : Valid F b := ((pins_marked Q H.left H.high).plus hK).toValid
  refine ⟨(h / m) • sites n F,(hf.sites_valid n).scale (by positivity),?_⟩
  have hx : pins Q + netRate V = point (V j) + F := by
    rw [he,add_left_comm]
  rw [pinned_add,exposure,dose_multiple,hx,sites_scale,sites_add,smul_add,add_assoc]

variable [NeZero n]

theorem site_dev_bound (r : Valid R b) (u : Valid (sites n (point v)) b)
    {R' : Rate (Config Q n)} (hs : 0 ≤ s)
    (q : Dist (Config Q n)) (p : Dist Q)
    (ho : Below (update q (R + s • sites n (point v))) (update q R')) :
    s*n * scoreDev (update q R) v ≤ err q (R + s • sites n (point v)) + err q R +
      2*(s*n)*(probe (pooled p (update q R')) v - probe (pooled p (update q R)) v) := by
  have h := r.gain_dev_scale u q hs
  have h' := (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (ho _ u.gain_convex) le_rfl) (show 0 ≤ 2*s by positivity))))
  rw [dev_site,av_gain_site p,av_gain_site p] at h'
  linarith

def states (p : Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ) (t : ℝ)
    (L K : Rate Q) (N : ℕ) (h : ℝ) (i : ℕ) :=
  update (iid p n) (pinned (full n W t L) K N h i)

def shiftCoeff (k : ℕ) (a b T M h : ℝ) (K : Rate Q) :=
  evidenceCoeff k a b T (M + h * (Fintype.card Q + mass K) + h)

theorem shift_errors [NeZero m] (H : Window W a b) (l : Marked L a b)
    (hl : mass L ≤ M) (k' : Marked K a b) (ht : t ∈ Set.Icc 0 T) (hh : 0 ≤ h)
    (i : ℕ) (hi : i < m*n) (p : Dist Q) (hv : v ∈ box Q a b) :
    let R := pinned (full n W t L) K (m*n) h i
    err (iid p n) (R + (h/m) • sites n (point v)) + err (iid p n) R ≤
      2 * shiftCoeff k a b T M h K * √n := by
  let L' := L + exposure K (m*n) h i
  have hl' : Marked L' a b := l.plus (H.exposure_marked k' hh _ _)
  let m' := M + h * (Fintype.card Q + mass K)
  have he : mass L' ≤ m' := add_le_add hl (exposure_mass k'.toValid hh i hi.le)
  have hy : h/m ≤ h := div_le_self hh (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))
  have hz : mass (L' + (h/m) • point v) ≤ m' + h := by
    rw [mass_add,mass_smul,mass_point,mul_one]
    exact add_le_add he hy
  have hz' := hl'.plus ((Marked.single H.pos.le H.one hv).scale
    (show 0 ≤ h / (m:ℝ) by positivity))
  dsimp only
  rw [pinned_full,← sites_scale,← full_plus,shiftCoeff]
  have h1 := full_err hz' H.pos H.mem ht hz p (n := n)
  have h2 := full_err hl' H.pos H.mem ht (he.trans (le_add_of_nonneg_right hh)) p (n := n)
  rw [two_mul,add_mul]
  exact add_le_add h1 h2

end
end Selection


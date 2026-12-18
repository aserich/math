module
public import Selection.GainDeviation

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} {n k : ℕ} {a b C D I M t : ℝ} {W : (Fin k → Q) → ℝ}
  {L K : Rate Q} {R : Rate (Config Q n)}

def liftSite (i : Fin n) (v : Q → ℝ) (z : Config Q n) := v (z i)
def sites (n : ℕ) (L : Rate Q) : Rate (Config Q n) := ∑ i, push L (liftSite i)
def full (n : ℕ) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) :
    Rate (Config Q n) := graphRate W t + sites n L

theorem liftSite_ct (i : Fin n) : Continuous (liftSite (Q := Q) i) :=
  continuous_pi fun z => continuous_apply (z i)

theorem sites_apply (n : ℕ) (L : Rate Q) (f : (Config Q n → ℝ) → ℝ) :
    sites n L f = ∑ i, L fun v => f (liftSite i v) := by
  simp only [sites,Finset.sum_apply,push]

@[simp] theorem sites_zero (n : ℕ) : sites n (0 : Rate Q) = 0 := by
  ext f
  simp [sites_apply]

theorem sites_add (n : ℕ) (L K : Rate Q) : sites n (L+K) = sites n L + sites n K := by
  ext f
  simp only [sites_apply,Pi.add_apply,Finset.sum_add_distrib]

theorem sites_scale (n : ℕ) (t : ℝ) (L : Rate Q) : sites n (t • L) = t • sites n L := by
  ext f
  simp only [sites_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem sites_mass (n : ℕ) (L : Rate Q) : mass (sites n L) = n * mass L := by
  simp only [mass,sites_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Regular.sites_reg (r : Regular L) (n : ℕ) : Regular (sites n L) :=
  reg_sum _ fun i _ => r.push_map (liftSite_ct i)

theorem sites_support (h : Supports L (box Q a b)) (n : ℕ) :
    Supports (sites n L) (box (Config Q n) a b) :=
  support_sum _ fun i _ => h.push_map (T := box (Config Q n) a b) (liftSite_ct i) fun _ hv z => hv (z i)

theorem Valid.sites_valid (r : Valid L b) (n : ℕ) : Valid (sites n L) b :=
  ⟨r.sites_reg _,r.ge,sites_support r.supp _⟩

theorem Marked.sites_marked (r : Marked L a b) (n : ℕ) : Marked (sites n L) a b :=
  ⟨r.sites_valid _,r.floor,sites_support r.slab _⟩

theorem graph_marked [NeZero n] (ha : 0 ≤ a) (hb : 1 ≤ b)
    (h : ∀ z, W z ∈ Set.Icc a b) (ht : 0 ≤ t) :
    Marked (graphRate (V := Fin n) W t) a b := by
  rw [graph_eq]
  exact (marked_of_support (draw_mean _ _).toRegular ha hb
    (draw_support _ fun _ _ => h _)).scale (by positivity)

theorem full_marked [NeZero n] (r : Marked L a b) (h : ∀ z, W z ∈ Set.Icc a b)
    (ht : 0 ≤ t) : Marked (full n W t L) a b :=
  (graph_marked r.floor r.ge h ht).plus (r.sites_marked n)

theorem full_valid [NeZero n] (r : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (ht : 0 ≤ t) : Valid (full n W t L) b :=
  (graph_valid r.ge h ht).plus (r.sites_valid n)

theorem full_mass [NeZero n] (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) :
    mass (full n W t L) = n * (t + mass L) := by
  rw [full,mass_add,graph_mass,sites_mass,Fintype.card_fin,mul_add]

theorem full_plus (n : ℕ) (W : (Fin k → Q) → ℝ) (t : ℝ) (L K : Rate Q) :
    full n W t (L+K) = full n W t L + sites n K := by rw [full,full,sites_add,add_assoc]

theorem full_time (n : ℕ) (W : (Fin k → Q) → ℝ) (t s : ℝ) (L : Rate Q) :
    full n W (t+s) L = full n W t L + s • graphRate W 1 := by
  have he : graphRate (V := Fin n) W s = s • graphRate W 1 := by
    ext f
    simp only [graphRate,Pi.smul_apply,smul_eq_mul]
    ring
  rw [full,full,graph_add,he,add_right_comm]

variable {Z : Type} [TopologicalSpace Z] {G : Z → Rate Q}

theorem Varies.sites_var (r : Varies G) (n : ℕ) : Varies fun z => sites n (G z) := by
  intro A _ a f ha hf
  simp only [sites_apply]
  exact continuous_finsetSum _ fun i _ =>
    r ha (f := fun z v => f z (liftSite i v))
      (hf.comp (continuous_fst.prodMk ((liftSite_ct i).comp continuous_snd)))

theorem graph_var (n : ℕ) (W : (Fin k → Q) → ℝ) {s : Z → ℝ} (hs : Continuous s) :
    Varies fun z => graphRate (V := Fin n) W (s z) := by
  intro A _ a f ha hf
  unfold graphRate
  exact ((continuous_const.mul (hs.comp ha)).div_const _).mul
    (continuous_finsetSum _ fun _ _ => hf.comp (continuous_id.prodMk continuous_const))

theorem Varies.full_var (r : Varies G) (n : ℕ) (W : (Fin k → Q) → ℝ)
    {s : Z → ℝ} (hs : Continuous s) : Varies fun z => full n W (s z) (G z) := by
  intro A _ a f ha hf
  exact (graph_var n W hs ha hf).add (Varies.sites_var @r n ha hf)

end
end Selection


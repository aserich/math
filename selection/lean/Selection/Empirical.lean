module
public import Selection.Mixture

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}

def marg (q : Dist (Config Q n)) (i : Fin n) : Dist Q := q.image fun z => z i

theorem marg_E (q : Dist (Config Q n)) (i : Fin n) (v : Q → ℝ) :
    (marg q i).E v = q.E fun z => v (z i) := q.image_E _ _

theorem marg_ct (i : Fin n) : Continuous fun q : Dist (Config Q n) => marg q i :=
  Dist.image_ct _

theorem marg_all_ct : Continuous (marg (Q := Q) (n := n)) :=
  continuous_pi fun i => marg_ct i

theorem iid_marg (p : Dist Q) (i : Fin n) : marg (iid p n) i = p := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Dist.ext_E
      intro f
      rw [marg_E,iid_succ]
      simp only [Fin.cons_zero,Dist.const]
    apply Dist.ext_E
    intro f
    rw [marg_E,iid_succ]
    simp only [Fin.cons_succ,Dist.const,← marg_E,ih]

theorem marg_comb {x y z : Dist (Config Q n)} (h : Comb a b x y z) (i : Fin n) :
    Comb a b (marg x i) (marg y i) (marg z i) := by
  classical
  intro c
  exact h.average (fun w => if w i = c then 1 else 0)

def ensemble (p : Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) :=
  update (iid p n) (full n W t L)

def free (p : Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) :=
  cost (iid p n) (full n W t L)

theorem density_eq (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (n : ℕ) :
    density p W t n = free p n W t 0 / n := by
  rw [free,full,sites_zero,add_zero]
  rfl

variable [NeZero n]

def empirical (q : Dist (Config Q n)) : Trial Q :=
  lawOf (marg q 0) (draw (Dist.uniform (Fin n)) (marg q))

theorem empirical_test (q : Dist (Config Q n)) {f : Dist Q → ℝ} (hf : Continuous f) :
    av (empirical q) f = (Dist.uniform (Fin n)).E (fun i => f (marg q i)) :=
  mixture_eq _ _ _ hf

theorem empirical_ct : Continuous (empirical (Q := Q) (n := n)) := by
  refine law_ct fun f hf => ?_
  simp only [empirical_test _ hf]
  exact Dist.continuous_E continuous_const fun i => hf.comp (marg_ct i)

theorem empirical_probe (hv : 0 ≤ v) :
    CTest (fun q : Dist (Config Q n) => probe (empirical q) v) := by
  refine ⟨(av_ct (ridge_p v)).comp empirical_ct,?_⟩
  intro x y z a b ha hb he h
  simp only [probe,empirical_test _ (ridge_p v)]
  rw [← Dist.left,← Dist.left,← Dist.add]
  exact Dist.mono _ fun i => (c_ridge hv).mix ha hb he (marg_comb h i)

def pooled (p : Dist Q) (ρ : Trial (Config Q n)) : Trial Q :=
  mixLaw p (av ρ) empirical

theorem av_pooled (p : Dist Q) (ρ : Trial (Config Q n)) {f : Dist Q → ℝ} (hf : Continuous f) :
    av (pooled p ρ) f = av ρ (fun q => av (empirical q) f) :=
  av_mixLaw (av_mean ρ) p empirical_ct hf

theorem pooled_ct (p : Dist Q) : Continuous (pooled (n := n) p) := by
  refine law_ct fun f hf => ?_
  simp only [av_pooled _ _ hf]
  exact av_ct ((av_ct hf).comp empirical_ct)

theorem pooled_below (p : Dist Q) {ρ' : Trial (Config Q n)} (h : Below ρ ρ') :
    Below (pooled p ρ) (pooled p ρ') := by
  intro f hf
  rw [av_pooled _ _ hf.ct,av_pooled _ _ hf.ct]
  refine h _ ⟨(av_ct hf.ct).comp empirical_ct,?_⟩
  intro x y z a b ha hb he hm
  simp only [empirical_test _ hf.ct]
  rw [← Dist.left,← Dist.left,← Dist.add]
  exact Dist.mono _ fun i => hf.mix ha hb he (marg_comb hm i)

theorem energy_empirical (W : (Fin k → Q) → ℝ) (q : Dist (Config Q n)) :
    energy W (empirical q) =
      (Dist.uniform (Fin k → Fin n)).E (fun w => phi (multi W (marg q ∘ w))) := by
  have hh := batch_law_eq (marg q 0) (Dist.uniform (Fin n)) (marg q)
    k (interaction_ct W)
  rw [batch_uniform] at hh
  exact hh

theorem gain_site (v : Q → ℝ) (q : Dist (Config Q n)) :
    gain (sites n (point v)) q = n * probe (empirical q) v := by
  rw [gain,sites_apply,probe,empirical_test q (ridge_p v),Dist.uniform_E,Fintype.card_fin]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [mul_div_cancel₀ _ hn]
  exact sum_congr rfl fun i _ => congrArg phi (marg_E q i v).symm

theorem av_gain_site (p : Dist Q) (ρ : Trial (Config Q n)) (v : Q → ℝ) :
    av ρ (gain (sites n (point v))) = n * probe (pooled p ρ) v := by
  rw [funext (gain_site (n := n) v),av_left,probe,av_pooled p ρ (ridge_p v)]
  rfl

def scoreDev (ρ : Trial (Config Q n)) (v : Q → ℝ) :=
  dev ρ fun q => probe (empirical q) v

theorem dev_site (ρ : Trial (Config Q n)) (v : Q → ℝ) :
    dev ρ (gain (sites n (point v))) = n * scoreDev ρ v := by
  rw [funext (gain_site (n := n) v),dev_scale _ _ (by positivity)]
  rfl

end
end Selection


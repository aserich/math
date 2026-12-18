module
public import Selection.BitProduct

/-! Divergence of a finite mixture of product experiments from a product null. -/
@[expose] public section
open Selection Real Finset
noncomputable section
namespace Sparse.SBM
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

def llr (P Q : Selection.Dist Y) (y : Y) := log (P y) - log (Q y)

def kl (P Q : Selection.Dist Y) := P.E (llr P Q)

def uncertainty (p : Selection.Dist X) (K : X → Selection.Dist Y) :=
  ∑ y, weighted p entropy (fun x => p x * K x y)

theorem divergence_chain (p : Selection.Dist X) (K : X → Selection.Dist Y)
    (Q : Selection.Dist Y) :
    kl (mix p K) Q = p.E (fun x => kl (K x) Q) - (entropy p - uncertainty p K) := by
  have he (y) : weighted p entropy (fun x => p x * K x y) =
      xl (mix p K y) - p.E (fun x => xl (K x y)) - p.E (fun x => log (p x) * K x y) :=
    weighted_entropy p (v := fun x => K x y) (fun x => Dist.nn _ _)
  have hc : uncertainty p K = (mix p K).E (fun y => log (mix p K y)) -
      p.E (fun x => (K x).E (fun y => log (K x y))) - p.E (fun x => log (p x)) := by
    unfold uncertainty
    simp only [he,sum_sub_distrib]
    rw [← p.sum univ (fun x y => xl (K x y)),← p.sum univ (fun x y => log (p x) * K x y)]
    simp only [← mul_sum,Dist.one,mul_one]
    rfl
  unfold kl llr entropy
  rw [hc,Dist.sub,mix_E p K (fun y => log (Q y))]
  simp only [Dist.sub]
  ring

theorem product_kl {w v : I → ℝ} (hw : ∀ i, w i ∈ Set.Ioo (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Set.Ioo (0:ℝ) 1) :
    kl (bits w) (bits v) = ∑ i, kl (coin (w i)) (coin (v i)) := by
  have he (y : I → Bool) : llr (bits w) (bits v) y =
      ∑ i, llr (coin (w i)) (coin (v i)) (y i) := by
    unfold llr bits
    rw [joint_apply,joint_apply,Real.log_prod (fun i _ => (coin_pos (hw i) (y i)).ne'),
      Real.log_prod (fun i _ => (coin_pos (hv i) (y i)).ne'),sum_sub_distrib]
  unfold kl
  rw [funext he]
  rw [Dist.sum (bits w) univ (fun y i => llr (coin (w i)) (coin (v i)) (y i))]
  exact sum_congr rfl fun i _ => marginal (fun j => coin (w j)) i (llr (coin (w i)) (coin (v i)))

theorem bernoulli_kl {t w : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hw : 0 < w) (hu : t*w < 1) :
    kl (coin (t*w)) (coin t) = t * phi w + phi (1-t*w) - phi (1-t) +
      t * (w-1) * log (1-t) := by
  have hv : t*w ∈ Set.Icc (0:ℝ) 1 := ⟨(mul_pos ht.1 hw).le,hu.le⟩
  simp only [kl,llr,Dist.E,Fintype.sum_bool,coin_apply hv,coin_apply (Set.Ioo_subset_Icc_self ht),
    Bool.false_eq_true,ite_false,ite_true,phi,log_mul ht.1.ne' hw.ne']
  ring

/-- The compensator cancels exactly under the one-site balance condition. -/
theorem mean_bernoulli_kl (p : Selection.Dist X) {w : X → ℝ} {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ x, 0 < w x) (hu : ∀ x, t*w x < 1)
    (hm : p.E w = 1) :
    p.E (fun x => kl (coin (t*w x)) (coin t)) =
      t * p.E (fun x => phi (w x)) + p.E (fun x => phi (1-t*w x)) - phi (1-t) := by
  simp only [bernoulli_kl ht (hw _) (hu _),p.add,p.sub,p.right,p.left,p.const,hm]
  ring

/-- Conditional Bernoulli chain rule, including the absent-edge error. -/
theorem graph_chain (p : Selection.Dist X) {W : X → I → ℝ} {t a b : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ x i, 0 < W x i) (hu : ∀ x i, t*W x i < 1)
    (hm : ∀ i, p.E (fun x => W x i) = 1)
    (ha : ∀ i, p.E (fun x => phi (W x i)) = a)
    (hb : ∀ i, p.E (fun x => phi (1-t*W x i)) = b) :
    let K := fun x => bits (fun i => t*W x i)
    kl (mix p K) (bits (fun _ => t)) = Fintype.card I * (t*a+b-phi (1-t)) -
      (entropy p - uncertainty p K) := by
  intro K
  rw [divergence_chain]
  congr 1
  have h (x) : kl (K x) (bits fun _ => t) =
      ∑ i, kl (coin (t*W x i)) (coin t) :=
    product_kl (fun i => ⟨mul_pos ht.1 (hw _ _),hu _ _⟩) (fun _ => ht)
  simp only [h]
  rw [p.sum univ (fun x i => kl (coin (t*W x i)) (coin t))]
  have e (i) : p.E (fun x => kl (coin (t*W x i)) (coin t)) = t*a+b-phi (1-t) := by
    rw [mean_bernoulli_kl p (w := fun x => W x i) ht (fun x => hw _ _) (fun x => hu _ _)
      (hm i),ha i,hb i]
  simp [e]
  ring


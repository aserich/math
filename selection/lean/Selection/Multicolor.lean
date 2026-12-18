module
public import Selection.BinarySymmetry
public import Selection.GraphThreshold

/-! A permutation-invariant trial with rare informative messages. -/
@[expose] public section
open Real Finset Filter Topology Selection Selection.Optimizers
noncomputable section
namespace Sparse.Potts
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {a b d θ r : ℝ}

def divergence (q z : ℝ) :=
  (phi (1+(q-1)*z) + (q-1)*phi (1-z))/q

def factor (z : ℝ) (i j : Q) :=
  1+z*((Fintype.card Q:ℝ)*(if i=j then 1 else 0)-1)

def pastel (i : Q) : Selection.Dist Q :=
  ⟨fun j => (Dist.uniform Q j + (atom i) j)/2,fun j =>
    div_nonneg (add_nonneg ((Dist.uniform Q).nn _) ((atom i).nn _)) (by norm_num),by
    rw [← sum_div,sum_add_distrib,(Dist.uniform Q).one,(atom i).one];norm_num⟩

theorem pastel_apply (i j : Q) : pastel i j =
    ((Fintype.card Q:ℝ)⁻¹ + (if i=j then 1 else 0))/2 := by
  change ((Fintype.card Q:ℝ)⁻¹ + atom i j)/2 = _
  rw [atom_apply];simp [eq_comm]

def reports (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] :=
  lawOf (Dist.uniform Q) (draw (Dist.uniform Q) pastel)

def trial (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (r : ℝ) :=
  chord (Dist.uniform Q) (pureLaw (Dist.uniform Q)) (reports Q) r

theorem reports_eval {f : Selection.Dist Q → ℝ} (hf : Continuous f) :
    av (reports Q) f = (Dist.uniform Q).E (fun i => f (pastel i)) :=
  mixture_eq _ _ _ hf

theorem trial_eval (hr : r ∈ Set.Icc (0:ℝ) 1) {f : Selection.Dist Q → ℝ} (hf : Continuous f) :
    av (trial Q r) f = (1-r)*f (Dist.uniform Q) + r*(Dist.uniform Q).E (fun i => f (pastel i)) := by
  rw [trial,chord_eval _ _ _ _ hf,clip01_eq hr,av_pure,reports_eval hf]

theorem bary (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (r : ℝ) :
    Bary (Dist.uniform Q) (trial Q r) := by
  refine chord_bary (pure_bary _) ?_ _
  intro j
  rw [reports_eval (Dist.continuous_apply j)]
  change (Dist.uniform Q).E (fun i => (Dist.uniform Q j + atom i j)/2) = _
  rw [Dist.uniform_E,← sum_div,sum_add_distrib]
  have hh (i : Q) : atom i j = atom j i := by
    by_cases h : i=j <;> simp [atom_apply,h,Ne.symm]
  simp only [hh,(atom j).one,sum_const,card_univ,nsmul_eq_mul,
    show Dist.uniform Q j = (Fintype.card Q:ℝ)⁻¹ from rfl]
  field_simp
  ring

theorem invariant (r : ℝ) (e : Equiv.Perm Q) :
    rotated (trial Q r) e = trial Q r := by
  have he : (Dist.uniform Q).image e = Dist.uniform Q := by
    exact Selection.Dist.ext fun i => image_value e _ _
  have hp (i : Q) : (pastel i).image e = pastel (e i) := by
    apply Selection.Dist.ext
    intro j
    rw [image_value]
    simp only [pastel_apply,Equiv.eq_symm_apply]
  refine av_ext fun f hf => ?_
  have hfc : Continuous (fun x : Selection.Dist Q => f (x.image e)) :=
    hf.comp (Selection.Dist.image_ct e)
  rw [rotated_average _ _ hf,trial,chord_eval _ _ _ _ hfc,chord_eval _ _ _ _ hf,
    av_pure,av_pure,he,reports_eval hfc,reports_eval hf]
  simp only [hp,Dist.uniform_E,Equiv.sum_comp e (fun j => f (pastel j))]

theorem intensity (θ : ℝ) (i : Q) : message θ (pastel i) = factor (θ/2) i := by
  ext j
  rw [message,direction,factor]
  change 1 + θ * ((Fintype.card Q:ℝ) * (((Fintype.card Q:ℝ)⁻¹ + atom i j)/2) - 1) = _
  simp only [atom_apply]
  field_simp
  ring_nf

theorem constant (θ : ℝ) (Q : Type) [Fintype Q] [Nonempty Q] :
    message θ (Dist.uniform Q) = 1 := by
  ext i
  simp [message,direction,show Dist.uniform Q i = (Fintype.card Q:ℝ)⁻¹ from rfl]

theorem average (z : ℝ) (i : Q) : (Dist.uniform Q).E (factor z i) = 1 := by
  simp [factor,Dist.uniform_E,sum_add_distrib,sum_sub_distrib,← mul_sum]

theorem mixed (z : ℝ) (i j : Q) : (pastel j).E (factor z i) = factor (z/2) i j := by
  have hf : (pastel j).E (factor z i) =
      ((Dist.uniform Q).E (factor z i) + factor z i j)/2 := by
    simp [Selection.Dist.E,pastel_apply,ite_mul,add_mul,div_mul_eq_mul_div,
      ← sum_div,sum_add_distrib]
    rfl
  rw [hf,average,factor,factor];ring

theorem pair_average (a b : ℝ) (i j : Q) :
    (Dist.uniform Q).E (fun k => factor a i k * factor b j k) = factor (a*b) i j := by
  have h (k : Q) : factor a i k * factor b j k =
      (1-b) * factor a i k + (if j=k then b*Fintype.card Q*factor a i j else 0) := by
    by_cases h : j=k
    · subst k; simp [factor];ring
    simp [factor,h];ring
  simp only [h,Selection.Dist.add,Selection.Dist.left,average]
  rw [Dist.uniform_E]
  simp [factor]
  field_simp
  ring

theorem pair_divergence (z : ℝ) (i : Q) :
    (Dist.uniform Q).E (fun j => phi (factor z i j)) = divergence (Fintype.card Q) z := by
  have he (j : Q) : phi (factor z i j) = phi (1-z) +
      (if i=j then phi (1+(Fintype.card Q-1:ℝ)*z)-phi (1-z) else 0) := by
    by_cases h : i=j
    · simp [factor,h,mul_comm]
    simp [factor,h,sub_eq_add_neg]
  simp only [he,Dist.uniform_E,sum_add_distrib,divergence]
  simp
  ring

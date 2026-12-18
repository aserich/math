module
public import Selection.Soften
public import Selection.Hybrid

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q]

def joint (u : I → Dist Q) : Dist (I → Q) :=
  ⟨fun z => ∏ i, u i (z i),fun z => prod_nonneg (fun _ _ => Dist.nn _ _),by
    rw [← Fintype.prod_sum]
    simp⟩

theorem joint_ct : Continuous (joint (I := I) (Q := Q)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun z => continuous_finsetProd _ fun i _ =>
    (Dist.continuous_apply (z i)).comp (continuous_apply i)

theorem joint_apply (u : I → Dist Q) (z : I → Q) : joint u z = ∏ i, u i (z i) := rfl

theorem joint_independent (p : Dist Q) :
    joint (fun _ : I => p) = independent p := rfl

theorem joint_update (u : I → Dist Q) (i : I) (p : Dist Q) (z : I → Q) :
    joint (Function.update u i p) z = p (z i) * ∏ j ∈ univ.erase i, u j (z j) := by
  rw [joint_apply,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  exact congrArg (p (z i) * ·) (prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (mem_erase.mp hj).1])

theorem joint_mix (u : I → Dist Q) (i : I) (p : Dist Q) (z : I → Q) :
    p.E (fun c => joint (Function.update u i (atom c)) z) =
    joint (Function.update u i p) z := by
  simp only [joint_update,Dist.right]
  have h : p.E (fun c => atom c (z i)) = p (z i) := by
    classical
    change (∑ c, p c * (if c = z i then 1 else 0)) = _
    simp
  rw [h]

variable {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

theorem multi_eq (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) :
    multi W u = (joint u).E W := rfl

theorem multi_bounds (h : ∀ z, W z ∈ Set.Icc a b) (u : Fin k → Dist Q) :
    multi W u ∈ Set.Icc a b := (joint u).bounds h

theorem multi_ct : Continuous (Function.uncurry (multi (k := k) (Q := Q))) :=
  Dist.continuous_E (joint_ct.comp continuous_snd) fun i => (continuous_apply i).comp continuous_fst

theorem multi_u (W : (Fin k → Q) → ℝ) : Continuous (multi W) :=
  multi_ct.comp (continuous_const.prodMk continuous_id)

theorem slice_ct (j : Fin k) :
    Continuous (fun z : ((Fin k → Q) → ℝ) × (Fin k → Dist Q) => slice z.1 z.2 j) :=
  continuous_pi fun _ => multi_ct.comp
    (continuous_fst.prodMk (continuous_snd.update j continuous_const))

theorem slice_u (W : (Fin k → Q) → ℝ) (j : Fin k) :
    Continuous (fun u => slice W u j) :=
  (slice_ct j).comp (continuous_const.prodMk continuous_id)

theorem slice_mem (h : ∀ z, W z ∈ Set.Icc a b) (u : Fin k → Dist Q) (j : Fin k) :
    slice W u j ∈ box Q a b := fun _ => multi_bounds h _

theorem multi_update (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) (j : Fin k)
    (p : Dist Q) :
    multi W (Function.update u j p) = p.E (slice W u j) := by
  unfold slice
  simp only [multi_eq]
  change (∑ z, joint (Function.update u j p) z * W z) =
    p.E (fun c => ∑ z, joint (Function.update u j (atom c)) z * W z)
  rw [p.sum univ (fun c z => joint (Function.update u j (atom c)) z * W z)]
  exact sum_congr rfl fun z _ => by rw [p.right,joint_mix]

theorem multi_at (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) (j : Fin k) :
    (u j).E (slice W u j) = multi W u := by
  rw [← multi_update,Function.update_eq_self]

theorem multi_mix (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) (i : Fin k)
    (h : Comb a b p q r) :
    multi W (Function.update u i r) =
    a * multi W (Function.update u i p) + b * multi W (Function.update u i q) := by
  rw [multi_update,multi_update,multi_update,h.average]

theorem slice_mix (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) (i j : Fin k)
    (he : a + b = 1) (h : Comb a b p q r) :
    slice W (Function.update u i r) j = a • slice W (Function.update u i p) j +
          b • slice W (Function.update u i q) j := by
  ext c
  simp only [slice,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hij : i = j
  · simp only [hij,Function.update_idem,← add_mul,he,one_mul]
  rw [Function.update_comm hij,Function.update_comm hij,Function.update_comm hij]
  exact multi_mix _ _ _ h

theorem c_slice (h : ∀ z, W z ∈ Set.Icc 0 b) (u : Fin k → Dist Q) (i j : Fin k)
    {F : (Q → ℝ) → ℝ} (hf : ConeTest F) :
    CTest (fun p => F (slice W (Function.update u i p) j)) := by
  refine ⟨hf.ct.comp ((slice_u W j).comp (continuous_const.update i continuous_id)),?_⟩
  intro p q r a c ha hc he hm
  rw [slice_mix W u i j he hm]
  exact hf.cv.2 (box_nn (slice_mem h _ _)) (box_nn (slice_mem h _ _)) ha hc he

theorem multi_blur (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) (s : ℝ) :
    multi (blur s W) u = soft s (multi W u) := E_blur (joint u) s W

theorem slice_blur (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) (j : Fin k) (s : ℝ) :
    slice (blur s W) u j = blur s (slice W u j) :=
  funext fun _ => multi_blur _ _ _

end
end Selection


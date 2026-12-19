module

public import MultiView.Integer

@[expose] public section

/-!
Allow unequal view dimensions. Each coordinate has a designated owner.
Every extra slot is filled with independent standard noise in the
probability space. These slots can be set to zero by the actual decoder.
-/

namespace MultiView.Many.Padding
open MultiView.Gaussian MultiView.Information Matrix Finset
noncomputable section

private theorem extend_det {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (C : Matrix J J ℝ) (X : Matrix K K ℝ) (p : K → Prop) [DecidablePred p]
    (e : J ≃ Subtype p) (h1 : ∀ i j, X (e i).val (e j).val = C i j)
    (h0 : ∀ i, ¬p i → ∀ j, X i j = (1 : Matrix K K ℝ) i j) : X.det = C.det := by
  have hother : X.toSquareBlockProp (fun j => ¬p j) = 1 := by
    ext i j
    rw [toSquareBlockProp,toBlock_apply,h0 i.val i.property]
    simp only [Matrix.one_apply,Subtype.ext_iff]
  have hkeep : (X.toSquareBlockProp p).submatrix e e = C := by
    ext i j
    exact h1 i j
  rw [X.twoBlockTriangular_det p (by
    intro i hi j hj
    rw [h0 i hi j, one_apply_ne (show i ≠ j from fun eq => hi (eq.symm ▸ hj))]),
    hother, det_one, mul_one, ← Matrix.det_submatrix_equiv_self e,hkeep]

variable {V J : Type*} [Fintype V] [LinearOrder V] [Fintype J] [DecidableEq J]
    (owner : J → V) (C : Matrix J J ℝ)

def keep (x : V × J) := x.1 = owner x.2

instance : DecidablePred (keep owner) := by unfold keep; infer_instance

def embed (j : J) := (owner j,j)

def pad : Joint V J :=
  Matrix.of fun i j => if keep owner i ∧ keep owner j then C i.2 j.2 else (1 : Joint V J) i j

omit [Fintype V] [Fintype J] in
theorem embed_entry (i j : J) : pad owner C (embed owner i) (embed owner j) = C i j := by
  simp [pad,keep,embed]

theorem pad_det : (pad owner C).det = C.det := by
  let e : J ≃ Subtype (keep owner) :=
    { toFun := fun j => ⟨embed owner j,rfl⟩
      invFun := fun x => x.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨v,j⟩,h⟩
        change v = owner j at h
        subst v
        rfl }
  exact extend_det C _ _ e (embed_entry owner C) (fun i hi j => by simp [pad,hi])

theorem pad_block_det (p : V × J → Prop) [DecidablePred p] :
    ((pad owner C).toBlock p p).det =
    (C.toBlock (fun i => p (embed owner i)) (fun i => p (embed owner i))).det := by
  let f := fun i => p (embed owner i)
  let g := fun x : Subtype p => keep owner x.val
  let e : Subtype f ≃ Subtype g :=
    { toFun := fun i => ⟨⟨embed owner i.val, i.property⟩,rfl⟩
      invFun := fun x => ⟨x.val.val.2, by
        have ht : embed owner x.val.val.2 = x.val.val := Prod.ext (Eq.symm x.property) rfl
        change p (embed owner x.val.val.2)
        rw [ht]
        exact x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext (Eq.symm x.property) rfl)) }
  apply extend_det _ _ _ e
  · exact fun i j => embed_entry owner C i.val j.val
  · intro i hi j
    have ht : ¬keep owner i.val := hi
    rw [toBlock_apply, pad, of_apply, ite_eq_right (fun h => ht h.1)]
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]

theorem pad_cut (B : Finset V) :
    cut (pad owner C) B = logCut C (fun j => owner j ∈ B) := by
  rw [cut, logCut, pad_det, pad_block_det,pad_block_det]
  rfl


omit [Fintype V] [Fintype J] in
theorem pad_diff (i j : V × J) : (pad owner C - 1) i j =
    if keep owner i ∧ keep owner j then (C-1) i.2 j.2 else 0 := by
  simp only [Matrix.sub_apply, pad, of_apply]
  split
  · next h =>
    have eq : i = j ↔ i.2 = j.2 := ⟨fun he => congrArg Prod.snd he,
      fun he => Prod.ext (h.1.trans ((congrArg owner he).trans h.2.symm)) he⟩
    simp only [Matrix.one_apply,eq]
  · exact sub_self _

theorem pad_eval (v : V × J → ℝ) :
    v ⬝ᵥ ((pad owner C-1) *ᵥ v) =
      (v ∘ embed owner) ⬝ᵥ ((C-1) *ᵥ (v ∘ embed owner)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type_right, pad_diff, keep,
    Function.comp_apply, embed]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (owner i) (mem_univ _)]
  · simp [ite_mul]
  · intro v _ hn
    simp [hn]

variable {C}

theorem pad_small {h : ℝ} (hh : 0 ≤ h) (hs : Small C h) : Small (pad owner C) h := by
  intro v
  rw [pad_eval]
  refine (hs (v ∘ embed owner)).trans (mul_le_mul_of_nonneg_left ?_ hh)
  rw [dotProduct, dotProduct, Fintype.sum_prod_type_right (α₁ := V) (α₂ := J)]
  exact sum_le_sum fun i _ => single_le_sum (f := fun a => v (a,i)*v (a,i))
    (fun _ _ => mul_self_nonneg _) (mem_univ (owner i))

theorem pad_pos (hc : C.PosDef) (hs : Small C (1/2)) : (pad owner C).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [conjTranspose_apply, star_trivial,pad,of_apply]
    have he : C j.2 i.2 = C i.2 j.2 := by simpa using hc.1.apply i.2 j.2
    have ht : (1 : Joint V J) j i = (1 : Joint V J) i j := by
      by_cases h : i = j
      · rw [h]
      · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
    simp only [he, and_comm,ht]
  · intro v hv
    have ha := (abs_le.mp (pad_small owner (by norm_num) hs v)).1
    rw [sub_mulVec, one_mulVec, dotProduct_sub] at ha
    have hpos : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (self_nonneg _) (fun h => hv (dotProduct_self_eq_zero.mp h.symm))
    rw [star_trivial]
    linarith


variable (C) {I : Type*}

def extract (Y : Coord V I J → ℝ) (i : I) (d : J) := Y ((owner d,i),d)

def fill (Z : I → J → ℝ) (t : Coord V I J) :=
  if t.1.1 = owner t.2 then Z t.1.2 t.2 else 0

def shuffle (σ : Orders V I) (Z : I → J → ℝ) (i : I) (d : J) := Z (σ (owner d) i) d

open MultiView.Many.Finite

omit [Fintype V] [Fintype J] in
theorem zero_pair (p : Edge V) (d f : J)
    (h : ¬(p.val.1 = owner d ∧ p.val.2 = owner f)) :
    pairs (pad owner C) p d f = 0 := by
  have hn : (p.val.1,d) ≠ (p.val.2,f) := fun e => p.property.ne (congrArg Prod.fst e)
  change pad owner C (p.val.1,d) (p.val.2,f) = 0
  rw [pad,of_apply]
  split
  · next hh => exact (h hh).elim
  · exact one_apply_ne hn

theorem int_raw_mask (Y : Coord V I J → ℝ) (m : ℕ) (e : Tuple V I) (p : Edge V) :
    intRaw (encode m (pairs (pad owner C)) (fill owner (extract owner Y))) e p =
    intRaw (encode m (pairs (pad owner C)) Y) e p := by
  unfold intRaw
  refine sum_congr rfl fun d _ => sum_congr rfl fun f _ => ?_
  by_cases h : p.val.1 = owner d ∧ p.val.2 = owner f
  · simp only [encode,fill,extract,h.1,h.2,ite_true]
  · have hz (N : ℕ) : code m N 0 = 0 := by
      simp [Finite.code,clipped]
    simp only [encode,zero_pair owner C p d f h,hz,mul_zero,zero_mul]

/-- The decoder can erase the padding without changing any integer cost. -/
theorem weight_mask (Y : Coord V I J → ℝ) (m N : ℕ) :
    integerWeight N (encode m (pairs (pad owner C)) (fill owner (extract owner Y))) =
    integerWeight N (encode m (pairs (pad owner C)) Y) := by
  funext e
  unfold integerWeight
  simp only [int_raw_mask owner C Y]
  rfl


/-- The retained coordinates have exactly the requested covariance,
and different objects have zero cross-covariance. -/
theorem retained_covariance [Fintype I] [DecidableEq I]
    (hc : C.PosDef) (hs : Small C (1/2)) (i j : I) (d f : J) :
    let G := synth I (pad owner C)
    (G * Gᵀ) ((owner d,i),d) ((owner f,j),f) = if i = j then C d f else 0 := by
  dsimp only
  rw [gram (pad_pos owner hc hs)]
  exact congrArg (fun x => if i = j then x else 0) (embed_entry owner C d f)

open Filter Topology MeasureTheory ProbabilityTheory

/-- Different views can have different feature counts. The coordinates
of view v are the fiber of owner over v. The information condition and
the input to the solver involve only these original coordinates. -/
theorem recovery {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (a : V) (o : ∀ n, D n → V) (S : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (S n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (S n) h)
    {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*Real.log n ≤ logCut (S n) (fun j => o n j ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (D n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let P := pad (o n) (S n)
          let Z := extract (o n) (synth (Fin n) P *ᵥ x.ofLp)
          let Y := fill (o n) (shuffle (o n) σ Z)
          let m := bound V (D n) n
          let z := encode m (pairs P) Y
          ¬Program.Solves a σ (integerWeight (scale V (D n) m) z)})
      atTop (𝓝 0) := by
  let P := fun n => pad (o n) (S n)
  have hc : ∀ᶠ n in atTop, (P n).PosDef := by
    filter_upwards [pop, weak (1/2) (by norm_num)] with n hn hs
    exact pad_pos _ hn hs
  have hs (h : ℝ) (hh : 0 < h) : ∀ᶠ n in atTop, Small (P n) h := by
    filter_upwards [weak h hh] with n hn
    exact pad_small _ hh.le hn
  have hi : Sufficient P ε := by
    unfold Sufficient
    filter_upwards [info] with n hn
    intro B hb ht
    rw [show P n = pad (o n) (S n) from rfl,pad_cut]
    exact hn B hb ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) (integer_recovery a P hc hs he hi)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,hbad⟩
  refine ⟨σ,?_⟩
  let Y := display σ (synth (Fin n) (P n) *ᵥ x.ofLp)
  let m := bound V (D n) n
  let N := scale V (D n) m
  change ¬Program.Solves a σ
    (integerWeight N (encode m (pairs (P n)) (fill (o n) (extract (o n) Y)))) at hbad
  rw [show P n = pad (o n) (S n) from rfl,weight_mask] at hbad
  exact hbad

end
end MultiView.Many.Padding

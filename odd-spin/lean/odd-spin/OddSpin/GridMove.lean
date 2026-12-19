module
public import OddSpin.FixedSuffix

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Changing the uniform attachment coordinates -/

open Set
variable {T U : Shape} {n N i : ℕ} {m d t : ℝ} {F : Shape → Shape}
  {u : ℝ → ℝ} {f g : Shape → ℝ}

structure Schedule (u : ℝ → ℝ) : Prop where
  mono : Monotone u
  zero : u 0 = 0
  one : u 1 = 1

def warp (u : ℝ → ℝ) (T : Shape) : Shape := fun i j => u (T i j)

lemma Schedule.meas (hu : Schedule u) : Measurable (warp u) :=
  by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact hu.mono.measurable.comp (show Measurable (fun T : Shape => T i j) by fun_prop)

lemma Schedule.valid (hu : Schedule u) (h : Valid n T) : Valid n (warp u T) where
  nn i j := hu.zero.symm.le.trans (hu.mono (h.nn i j))
  le i j := (hu.mono (h.le i j)).trans hu.one.le
  diag i := by simp [warp,h.diag,apply_ite u,hu.zero,hu.one]
  comm i j := congrArg u (h.comm _ _)
  ultra i j k := hu.mono.map_min.ge.trans (hu.mono (h.ultra _ _ _))

lemma Schedule.born (hu : Schedule u) (T : Shape) (i : ℕ) :
    Tree.born (warp u T) i = u (Tree.born T i) := by
  by_cases hi : i=0
  · simp [hi,Tree.born,hu.zero]
  have : Nonempty (Fin i) := ⟨⟨0,Nat.pos_of_ne_zero hi⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin i => T i k) Finset.univ_nonempty
  have he : Tree.born T i = T i j :=
    le_antisymm (ciSup_le fun k => hj k (Finset.mem_univ _)) (born_ge j.isLt)
  rw [he]
  exact le_antisymm (ciSup_le fun k => hu.mono (hj k (Finset.mem_univ _))) (born_ge (T:=warp u T) j.isLt)

lemma Schedule.add (hu : Schedule u) (T : Shape) (n i : ℕ) (t : ℝ) :
    warp u (Tree.add T n i t) = Tree.add (warp u T) n i (u t) := by
  funext j k
  simp only [Tree.add,hu.born,warp,apply_ite u,hu.one,hu.mono.map_min,hu.mono.map_max]

lemma Test.sub' {X : Type} [MeasurableSpace X] {v w : X → ℝ} (hv : Test v) (hw : Test w) :
    Test (fun x => v x - w x) := by
  obtain ⟨a,ha⟩ := hv.bd
  obtain ⟨b,hb⟩ := hw.bd
  exact ⟨hv.meas.sub hw.meas,a+b,fun x => (abs_sub ..).trans (add_le_add (ha _) (hb _))⟩

lemma grown_bound {C : ℝ} (hn : 0<n) (hf : Test f)
    (h : ∀ i < n, (∫ T, ∫ t, f (add T n i t) ∂Replica.unit ∂law n) ≤ C) :
    (∫ T, f T ∂law (n+1)) ≤ C := by
  obtain ⟨r,hr⟩ := hf.bd
  have hi (i : ℕ) : Integrable (fun T => ∫ t, f (add T n i t) ∂Replica.unit) (law n) :=
    ((hf.comp (add_meas n i)).int _).integral_prod_left
  rw [grow_integral hn hf.meas hr]
  simp only [Tree.fresh]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hh := Finset.sum_le_sum (s:=Finset.range n) fun i hi => h i (Finset.mem_range.mp hi)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  rw [inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact hh

lemma integrate_step (u : ℝ → ℝ) (hu : Schedule u) (hf : Test f) (n i : ℕ)
    {C D : ℝ}
    (h₁ : ∀ T, Valid n T →
      (∫ t, |f (add T n i (u t)) - f (add T n i t)| ∂Replica.unit) ≤ C)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1,
      (∫ T, |f (add (warp u T) n i t) - f (add T n i t)| ∂law n) ≤ D) :
    (∫ T, ∫ t, |f (warp u (add T n i t)) - f (add T n i t)| ∂Replica.unit ∂law n) ≤ C+D := by
  let M := (law n).prod Replica.unit
  let a := fun x : Shape × ℝ => f (warp u (add x.1 n i x.2))
  let b := fun x : Shape × ℝ => f (add (warp u x.1) n i x.2)
  let c := fun x : Shape × ℝ => f (add x.1 n i x.2)
  have ha : Test a := hf.comp (hu.meas.comp (add_meas n i))
  have hb : Test b := hf.comp ((add_meas n i).comp
    ((hu.meas.comp measurable_fst).prodMk measurable_snd))
  have hc : Test c := hf.comp (add_meas n i)
  have h₀ : (∫ x, |a x-b x| ∂M) ≤ C := by
    rw [integral_prod _ ((ha.sub' hb).abs.int _)]
    apply (integral_mono_ae ((ha.sub' hb).abs.int M).integral_prod_left (integrable_const C) _).trans
    · simp
    filter_upwards [valid_ae n] with T hT
    simpa only [a,b,hu.add] using h₁ _ (hu.valid hT)
  have h₃ : (∫ x, |b x-c x| ∂M) ≤ D := by
    rw [integral_prod_symm _ ((hb.sub' hc).abs.int _)]
    apply (integral_mono_ae ((hb.sub' hc).abs.int M).integral_prod_right (integrable_const D) _).trans
    · simp
    filter_upwards [inside_unit] with t ht using h₂ t ⟨ht.1,ht.2.le⟩
  apply le_trans _ (add_le_add h₀ h₃)
  rw [←integral_add ((ha.sub' hb).abs.int _) ((hb.sub' hc).abs.int _)]
  have he := integral_prod _ ((ha.sub' hc).abs.int M)
  refine le_trans he.symm.le ?_
  exact integral_mono ((ha.sub' hc).abs.int _)
    (((ha.sub' hb).abs.int _).add ((hb.sub' hc).abs.int _)) fun _ => abs_sub_le .. 



lemma Schedule.origin (hu : Schedule u) : warp u 0 = 0 := by funext i j; exact hu.zero

theorem suffix_displacement {ms : List ℝ} (u : ℝ → ℝ) (hu : Schedule u)
    (h : ∀ t, |u t-t| ≤ d) (x : Spin ms) (hm : Levels m ms)
    (hf : Suffix n N F) :
    (∫ T, |moment x OneStep.sign N (F (warp u T)) -
       moment x OneStep.sign N (F T)| ∂law n) ≤
      n*((N:ℝ)^3*(2*d)) := by
  have hd := (abs_nonneg _).trans (h 0)
  induction n generalizing F with
  | zero => simp [law,hu.origin]
  | succ n ih =>
    rcases n with _|n
    · have hz : warp u (add 0 0 0 0) = add 0 0 0 0 := by rw [hu.add,hu.origin,hu.zero]
      simp only [law,integral_dirac,hz,sub_self,abs_zero]
      positivity
    have hg : Test (fun T => moment x OneStep.sign N (F T)) :=
      (test_reads x _ (range_small N)).test.comp hf.map
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (↑(n + 1 : ℕ) * ((N:ℝ)^3 * (2*d)))]
    apply grown_bound (Nat.succ_pos n) ((hg.comp hu.meas).sub' hg).abs
    intro i _
    exact integrate_step u hu hg _ _
      (fun T hT => attachment hf hT i hu.mono.measurable h x hm)
      (fun t ht => ih (hf.first i ht))

theorem displacement {ms : List ℝ} (u : ℝ → ℝ) (hu : Schedule u)
    (h : ∀ t, |u t-t| ≤ d) (x : Spin ms) (hm : Levels m ms) (n : ℕ) :
    (∫ T, |moment x OneStep.sign n (warp u T) -
       moment x OneStep.sign n T| ∂law n) ≤ 2*(n:ℝ)^4*d :=
  (suffix_displacement u hu h x hm (Suffix.id n)).trans_eq (by ring)

end
end OddSpin.Layer

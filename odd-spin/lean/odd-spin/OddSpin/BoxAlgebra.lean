module
public import OddSpin.TimeModulus

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Products, mixtures and partial revelation -/
open OneStep Set Moment
variable {ms : List ℝ} {x y z v : Box forest} {m q t : ℝ}

def mult (x y : Spin ms) := link Bool.xor x y

lemma mult_read (x y : Spin ms) (k : ℕ) (T : Shape) :
    moment (mult x y) sign k T = moment x sign k T * moment y sign k T :=
  test_link x y Bool.xor T _ (fun _ => sign) (fun _ => sign) (fun _ => sign)
    (fun _ _ u v => by cases u <;> cases v <;> norm_num [sign])

theorem mult_vec (x y : Spin ms) : vec (mult x y) = vec x * vec y := by
  funext i; cases i with
  | zero => exact funext fun _ => mult_read .. 
  | succ i => exact funext fun _ => mult_read ..

lemma near_mult (hx : Cube x) (hy : Cube y) (hz : Cube z) (hv : Cube v) (i : ℕ) :
    distAt (x*y) (z*v) i ≤ distAt x z i + distAt y v i := by
  have hl := ((hx.int i).sub (hz.int i)).abs
  have hr := ((hy.int i).sub (hv.int i)).abs
  simp only [Pi.sub_apply] at hl hr
  rw [distAt,distAt,distAt,←integral_add hl hr]
  refine integral_mono ((((hx.prod hy).int i).sub ((hz.prod hv).int i)).abs) (hl.add hr) fun s => ?_
  simp only [Pi.mul_apply]
  apply (abs_sub_le _ (z i s*y i s) _).trans
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hy.bd _ _))
    (mul_le_of_le_one_left (abs_nonneg _) (hz.bd _ _))

lemma near_inter (ht : t ∈ Icc (0:ℝ) 1) (hx : Cube x) (hy : Cube y)
    (hz : Cube z) (hv : Cube v) (i : ℕ) :
    distAt (inter t x y) (inter t z v) i ≤ distAt x z i + distAt y v i := by
  have hl := ((hx.int i).sub (hz.int i)).abs
  have hr := ((hy.int i).sub (hv.int i)).abs
  simp only [Pi.sub_apply] at hl hr
  rw [distAt,distAt,distAt,←integral_add hl hr]
  refine integral_mono ((((cube_inter ht hx hy).int i).sub
    ((cube_inter ht hz hv).int i)).abs) (hl.add hr) fun s => ?_
  simp only [inter,add_sub_add_comm,←mul_sub]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_mul ..).le.trans (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1])))
    ((abs_mul ..).le.trans (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg ht.1]; exact ht.2))))

lemma finite_mul (x y : Record) : ∃ z : Record, Same z.box (x.box*y.box) := by
  obtain ⟨ms,hms,_,⟨e⟩,⟨f⟩⟩ := merge_grids x.grid y.grid
  refine ⟨⟨_,hms,mult (e.refine x.mark) (f.refine y.mark)⟩,?_⟩
  simp only [Record.box,mult_vec]
  exact fun i => (e.same hms _ i).mul (f.same hms _ i)

lemma finite_mix (ht : t ∈ Ioo (0:ℝ) 1) (x y : Record) :
    ∃ z : Record, Same z.box (inter t x.box y.box) := by
  obtain ⟨ms,hms,_,⟨e⟩,⟨f⟩⟩ := merge_grids x.grid y.grid
  refine ⟨⟨_,hms,mixture ht (e.refine x.mark) (f.refine y.mark)⟩,
    (mixture_same ht _ _).trans ?_⟩
  intro i
  filter_upwards [e.same hms x.mark i,f.same hms y.mark i] with s ha hb
  simp only [inter,Record.box,ha,hb]

lemma close_binary (hx : x ∈ domain) (hy : y ∈ domain) (F : Box forest → Box forest → Box forest)
    (hf : ∀ a b : Record, ∃ w : Record, Same w.box (F a.box b.box))
    (hc : Cube (F x y)) (hp : Heat.CDF (pair (F x y)))
    (he : ∀ a b, Cube a → Cube b → ∀ i,
      distAt (F a b) (F x y) i ≤ distAt a x i + distAt b y i) :
    F x y ∈ domain := by
  obtain ⟨u,hu⟩ := hx.2.2
  obtain ⟨v,hv⟩ := hy.2.2
  choose w hw using fun n => hf (u n) (v n)
  refine ⟨hc,hp,w,fun i => ?_⟩
  have ht := (hu i).add (hv i)
  rw [zero_add] at ht
  exact squeeze_zero (fun _ => dist_ge ..) (fun n =>
    (dist_congr (hw n) _ i).le.trans (he _ _ (Record.cube _) (Record.cube _) _)) ht

lemma domain_mul (hx : x ∈ domain) (hy : y ∈ domain) : x*y ∈ domain := by
  have hc : Cube (x*y) := by simpa using hx.1.prod hy.1
  refine close_binary hx hy (· * ·) finite_mul hc ⟨⟨hc.pair_meas,?_⟩,?_⟩
    (fun _ _ ha hb => near_mult ha hb hx.1 hy.1)
  · intro t
    exact ⟨mul_nonneg (hx.2.1.range t).1 (hy.2.1.range t).1,
      (le_abs_self _).trans (hc.pair_bd _)⟩
  intro s t h
  exact mul_le_mul (hx.2.1.mono h) (hy.2.1.mono h) (hy.2.1.range _).1 (hx.2.1.range _).1

lemma domain_pow (hx : x ∈ domain) (k : ℕ) (hk : 0<k) : x^k ∈ domain := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · simpa [h] using hx
    rw [pow_succ]
    exact domain_mul (ih (Nat.pos_of_ne_zero h)) hx

lemma domain_mix (hx : x ∈ domain) (hy : y ∈ domain) (ht : t ∈ Icc (0:ℝ) 1) :
    inter t x y ∈ domain := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,show inter 0 x y = x by ext; simp [inter],hx]
  rcases ht.2.eq_or_lt with g|g
  · simp [g,show inter 1 x y = y by ext; simp [inter],hy]
  have hc := cube_inter ht hx.1 hy.1
  refine close_binary hx hy (inter t) (finite_mix ⟨h,g⟩) hc ⟨⟨hc.pair_meas,?_⟩,?_⟩
    (fun _ _ ha hb => near_inter ht ha hb hx.1 hy.1)
  · intro s
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx.2.1.range _).1)
      (mul_nonneg ht.1 (hy.2.1.range _).1),(le_abs_self _).trans (hc.pair_bd _)⟩
  intro s r he
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2.1.mono he) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hy.2.1.mono he) ht.1)



lemma domain_equiv (hx : x ∈ domain) (hy : Cube y) (hp : Heat.CDF (pair y))
    (he : Same x y) : y ∈ domain := by
  obtain ⟨u,h⟩ := hx.2.2
  exact ⟨hy,hp,u,h.same he⟩

def relabelPair (x : Box forest) (f : ℝ → ℝ) : Box forest
  | 0 => f
  | i+1 => x (i+1)

lemma newPair_cube (hx : Cube x) {f : ℝ → ℝ} (hf : Heat.CDF f) :
    Cube (relabelPair x f) where
  meas i := by cases i; exacts [hf.meas,hx.meas _]
  bd i := by
    cases i with
    | zero =>
      intro s
      change |f s| ≤ 1
      rw [abs_of_nonneg (hf.range s).1]
      exact (hf.range s).2
    | succ i => exact hx.bd _

theorem reveal (hm : m ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ y ∈ domain, pair y = Replica.plateau m q := by
  let z : Record := ⟨[m],⟨hm.1,hm.2.le,trivial⟩,signal m (Real.sqrt q)⟩
  have hp := Heat.plateau_profile m (Ioo_subset_Icc_self hq)
  refine ⟨relabelPair z.box (Replica.plateau m q),domain_equiv z.mem
    (newPair_cube z.cube hp) hp ?_,rfl⟩
  intro i
  cases i with
  | succ => rfl
  | zero =>
    change pair (vec (signal m _)) =ᵐ[Replica.unit] Replica.plateau m q
    have hn : ∀ᵐ t ∂Replica.unit, t ≠ m := by unfold Replica.unit; exact Measure.ae_ne _ _
    have hh : |Real.sqrt q| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
      exact ⟨zero_le_one,by simpa using hq.2.le⟩
    filter_upwards [inside_unit,hn] with s hs he
    rw [signal_pair hm hh hs,Real.sq_sqrt hq.1.le,Replica.plateau]
    simp only [le_iff_lt_or_eq,or_iff_left (Ne.symm he)]

theorem arena : Arena domain transport :=
  ⟨domain_compact,domain_profile,domain_cube,domain_acts,fun _ h => domain_pow h,
    fun _ _ => reveal⟩

end
end OddSpin.Layer

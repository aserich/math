module
public import OddSpin.TimePush

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Time changes on grids and on the common closure -/

open Clock Set Moment
variable {x y : Box forest} {ms : List ℝ} {W : Warp}

lemma order_map (W : Warp) (h : ordered ms) : ordered (ms.map W.s) := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    have ht : top (ms.map W.s) = W.s (top ms) := by
      cases ms
      · exact (schedule W).one.symm
      · rfl
    exact ⟨(schedule W).zero.symm.trans_lt (W.s.strictMono h.1),
      (W.s.monotone h.2.1).trans_eq ht.symm,ih h.2.2⟩

def moved (W : Warp) : {ms : List ℝ} → Trial ms → Trial (ms.map W.s)
  | [],x => x
  | m::_,x => node (W.s m) ((kids x).map (moved W))

lemma moved_read (W : Warp) (x : Trial ms) (T : Shape) (S : Team) :
    readout (moved W x) T S = readout x (warp W.s.symm T) S := by
  induction ms generalizing S with
  | nil =>
    change readout (ms:=[1]) x T S = readout (ms:=[1]) x (warp W.s.symm T) S
    apply test_congr _ _ (fun _ _ _ => rfl)
    intro m hm i _ j _
    simp only [List.mem_singleton] at hm
    rw [hm,warp,W.s.le_symm_apply,(schedule W).one]
  | cons m ms ih =>
    rw [moved,read_node,read_node,kids_node,
      cell_level (m:=W.s m) (u:=m) (T:=T) (U:=warp W.s.symm T) (S:=S)
        (by intro; intros; rw [warp,W.s.le_symm_apply])]
    simp only [Law.map_avg,ih]
    rfl

def changeMark (W : Warp) (x : Mark ms) : Mark (ms.map W.s) :=
  node 0 ((kids (ms:=ms++[1]) x).map (moved W))

lemma moved_moment (W : Warp) (x : Mark ms) (T : Shape) (k : ℕ) :
    moment (changeMark W x) OneStep.sign k T =
    moment x OneStep.sign k (warp W.s.symm T) := by
  change readout (ms:=0::(ms.map W.s++[1])) _ T _ = readout (ms:=0::(ms++[1])) _ _ _
  rw [changeMark,read_node,read_node,kids_node,
    cell_level (m:=0) (u:=0) (T:=T) (U:=warp W.s.symm T) (S:=Finset.range k)
      (by intro; intros; rw [warp,W.s.le_symm_apply,(schedule W).zero])]
  simp only [Law.map_avg,moved_read]

def transport (W : Warp) (x : Box forest) : Box forest
  | 0 => reindex W (pair x)
  | i+1 => fun T => x (i+1) (warp W.s.symm T)

lemma moved_raw (W : Warp) (x : Box forest) (i : ℕ) (T : Shape) :
    Tree.raw (transport W x) (degree i) T = Tree.raw x (degree i) (warp W.s.symm T) := by
  rw [raw_at,raw_at]; cases i <;> rfl

lemma moved_cube (W : Warp) (hx : Cube x) : Cube (transport W x) where
  meas i := by
    cases i with
    | zero => exact hx.pair_meas.comp W.inv.continuous.measurable
    | succ j => exact (hx.meas (j+1)).comp (schedule W.flip).meas
  bd i := by
    cases i with
    | zero => exact fun t => hx.pair_bd _
    | succ j => exact fun t => hx.bd _ _

lemma move_dist (W : Warp) (hx : Cube x) (hy : Cube y) (i : ℕ) :
    distAt (transport W x) (transport W y) i ≤ (W.K:ℝ)^degree i*distAt x y i := by
  rw [raw_dist (moved_cube _ hx) (moved_cube _ hy),raw_dist hx hy]
  simp only [moved_raw]
  exact tree_clock W _ (((raw_test hx _).sub' (raw_test hy _)).abs) fun _ => abs_nonneg _

def Record.mapped (W : Warp) (x : Record) : Record :=
  ⟨_,order_map W x.grid,changeMark W x.mark⟩

lemma Record.moved_same (W : Warp) (x : Record) :
    Same (x.mapped W).box (transport W x.box) := by
  refine raw_same (x.mapped W).cube (moved_cube W x.cube) fun i => ?_
  filter_upwards [valid_ae (degree i)] with T ht
  rw [moved_raw]
  exact (coord_raw _ _ _ ht).trans ((moved_moment W x.mark T _).trans
    (coord_raw _ _ _ ((schedule W.flip).valid ht)).symm)

lemma moved_limit (W : Warp) {u : ℕ → Record} (hx : Cube x)
    (h : Approaches (fun n => (u n).box) x) :
    Approaches (fun n => ((u n).mapped W).box) (transport W x) := by
  intro i
  apply squeeze_zero (fun _ => dist_ge ..) _ (show
    Tendsto (fun n => (W.K:ℝ)^degree i * distAt (u n).box x i) atTop (𝓝 0)
    from by simpa using (h i).const_mul ((W.K:ℝ)^degree i))
  intro n
  exact le_trans (le_of_eq (integral_congr_ae (((u n).moved_same W i).mono
    fun _ he => congrArg (fun t : ℝ => |t - _|) he))) (move_dist W (u n).cube hx i)

lemma domain_moved (W : Warp) (hx : x ∈ domain) : transport W x ∈ domain := by
  obtain ⟨u,hu⟩ := hx.2.2
  exact ⟨moved_cube W hx.1,Clock.monotone W hx.2.1,fun n => (u n).mapped W,
    moved_limit W hx.1 hu⟩

lemma undo (W : Warp) (x : Box forest) : transport W (transport W.flip x) = x := by
  have he (T : Shape) : warp W.flip.s.symm (warp W.s.symm T) = T := by
    funext i j; exact W.s.apply_symm_apply _
  funext i
  cases i with
  | zero => exact funext fun t => congrArg (pair x) (W.s.apply_symm_apply t)
  | succ j => exact funext fun T => congrArg (x (j+1)) (he T)

theorem domain_acts : Acts domain transport where
  closed W _ h := domain_moved W h
  onto W y h := ⟨_,domain_moved W.flip h,by rw [undo]; exact fun _ => .rfl⟩
  pair _ _ _ := rfl


end
end OddSpin.Layer

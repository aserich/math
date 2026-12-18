module
public import OnePool.PotentialThreshold

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability.Coupled
variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)
variable {L Q : Rate Bool} {N w : ℕ}

/-- The window step in (5) of Kumar et al. There are 2N
variable sections. Perfect messages enter from outside the chain. -/
abbrev Chain (N w : ℕ) := Fin (2*N+w-1) → Belief

def window [NeZero w] (x : Chain N w) (i : Fin (2*N)) :=
  pick (Selection.Dist.uniform (Fin w))
    (fun j => P.feed (x ⟨i.val+j.val, by omega⟩))

def response [NeZero w] (L : Rate Bool) (x : Chain N w) (i : Fin (2*N)) :=
  lawSum fair P.edge fun a => out fair (L ⋆ₛ copies (window P x i) (P.v a - 1))

def step [NeZero w] (L : Rate Bool) (x : Chain N w) : Chain N w := fun i =>
  lawSum fair (Selection.Dist.uniform (Fin w)) fun s =>
    if h : s.val ≤ i.val ∧ i.val - s.val < 2*N then
      response P L x ⟨i.val - s.val,h.2⟩ else perfect

theorem window_chan [NeZero w] (x : Chain N w) (i : Fin (2*N)) :
    Chan (window P x i) 2 :=
  pick_channel _ (by norm_num) fun _ => P.feed_chan _

theorem window_order [NeZero w] {x y : Chain N w} (ho : ∀ i, Below (x i) (y i))
    (i : Fin (2*N)) : Finer (window P x i) (window P y i) := by
  intro f hf
  unfold window Scheme.feed pick
  refine Selection.Dist.mono _ fun j => Selection.Dist.mono _ fun r => ?_
  exact message_mono (hard_block _).toChan (fun _ => ho _) 0 f hf

theorem response_order [NeZero w] (hl : Chan L 2) (hq : Chan Q 2) (hk : Finer L Q)
    {x y : Chain N w} (ho : ∀ i, Below (x i) (y i))
    (i : Fin (2*N)) : Below (response P L x i) (response P Q y i) := by
  intro f hf
  unfold response
  rw [lawSum_av _ _ _ hf.ct,lawSum_av _ _ _ hf.ct]
  refine P.edge.mono fun a => ?_
  have h : (1:ℝ) ≤ 2 := by norm_num
  have ha := window_chan P x i
  have hb := window_chan P y i
  let j := P.v a - 1
  have hc : Chan (copies (window P x i) j) (2^j) := stack_chan h fun _ => ha
  have hd : Chan (copies (window P y i) j) (2^j) := stack_chan h fun _ => hb
  have he : Finer (copies (window P x i) j) (copies (window P y i) j) :=
    stack_order h h (fun _ => ha) (fun _ => hb) (fun _ => window_order P ho i)
  exact compare_out (hl.both hc) (hq.both hd) (compare_both hl hq hc hd hk he) fair f hf

theorem step_order [NeZero w] (hl : Chan L 2) (hq : Chan Q 2) (hk : Finer L Q)
    {x y : Chain N w} (ho : ∀ i, Below (x i) (y i))
    (i) : Below (step P L x i) (step P Q y i) := by
  intro f hf
  unfold step
  rw [lawSum_av _ _ _ hf.ct,lawSum_av _ _ _ hf.ct]
  refine Selection.Dist.mono _ fun j => ?_
  split
  · exact response_order P hl hq hk ho _ f hf
  · exact le_rfl


theorem perfect_bottom : Below (pureLaw fair) perfect := by
  apply Bary.bottom
  intro i
  rw [perfect,lawSum_av _ _ _ (Selection.Dist.continuous_apply i)]
  simp only [av_pure]
  simp [Selection.Dist.E,Selection.atom_apply,mul_ite]

theorem step_bottom [NeZero w] (hl : Chan L 2) (x : Chain N w) (i) :
    Below (pureLaw fair) (step P L x i) := by
  intro f hf
  unfold step
  rw [lawSum_av _ _ _ hf.ct,← (Selection.Dist.uniform (Fin w)).const
    (av (pureLaw fair) f)]
  refine Selection.Dist.mono _ fun j => ?_
  split
  · unfold response
    rw [lawSum_av _ _ _ hf.ct,← P.edge.const (av (pureLaw fair) f)]
    refine P.edge.mono fun a => ?_
    have ht : (1:ℝ) ≤ 2 := by norm_num
    exact ((hl.both (stack_chan ht fun _ => window_chan P x _)).bary fair).bottom f hf
  · exact perfect_bottom f hf

theorem perfect_maximal {x : Belief} (h : Below perfect x) : x = perfect := by
  symm
  apply h.eq_of_moment
  have hh := (moment_range x 0).2
  have h₁ := perfect_moment 0
  have h₂ := h _ c_normSq
  rw [mag_norm] at hh h₁
  linarith

def rounds (L : Rate Bool) (N w' : ℕ) [NeZero w'] (n : ℕ) : Chain N w' :=
  (step P L)^[n] (fun _ => pureLaw fair)

/-- Comparison of iterates, independent of the window geometry. -/
theorem iterate_compare {ι : Type} (f g : (ι → Belief) → ι → Belief)
    (u : ι → Belief)
    (ho : ∀ {x y}, (∀ i, Below (x i) (y i)) → ∀ i, Below (f x i) (g y i))
    (n : ℕ) (i : ι) :
    Below (f^[n] u i) (g^[n] u i) := by
  induction n generalizing i with
  | zero =>
    rw [Function.iterate_zero_apply,Function.iterate_zero_apply]
    exact Below.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ho ih i

theorem iterate_progress {ι : Type} (f : (ι → Belief) → ι → Belief)
    (u : ι → Belief)
    (ho : ∀ {x y}, (∀ i, Below (x i) (y i)) → ∀ i, Below (f x i) (f y i))
    (hu : ∀ x i, Below (u i) (f x i))
    (m n : ℕ) (h : m ≤ n) (i : ι) :
    Below (f^[m] u i) (f^[n] u i) := by
  induction m generalizing n i with
  | zero =>
    cases n with
    | zero => exact Below.refl _
    | succ n =>
      rw [Function.iterate_succ_apply',Function.iterate_zero_apply]
      exact hu _ i
  | succ m ih =>
    obtain _|n := n
    · omega
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ho (ih n (by omega)) i

theorem rounds_order [NeZero w] (hl : Chan L 2) (hq : Chan Q 2) (hk : Finer L Q) (n i) :
    Below (rounds P L N w n i) (rounds P Q N w n i) :=
  iterate_compare (step P L : Chain N w → Chain N w) (step P Q) (fun _ => pureLaw fair)
    (step_order P hl hq hk) n i

theorem rounds_progress [NeZero w] (hl : Chan L 2) (m n) (h : m ≤ n) (i) :
    Below (rounds P L N w m i) (rounds P L N w n i) :=
  iterate_progress (step P L : Chain N w → Chain N w) (fun _ => pureLaw fair)
    (step_order P hl hl (Finer.refl L)) (step_bottom P hl) m n h i

local instance : Nonempty Belief := ⟨perfect⟩

theorem coupled_limit [NeZero w] (hl : Chan L 2) (i : Fin (2*N+w-1)) :
    Tendsto (fun n => rounds P L N w n i) atTop
      (𝓝 (limUnder atTop (fun n => rounds P L N w n i))) := by
  apply tendsto_nhds_limUnder
  let u := fun n => rounds P L N w n i
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_univ.tendsto_subseq (x:=u) fun _ => Set.mem_univ _
  have sub : ∀ {y : Belief} {ψ : ℕ → ℕ}, StrictMono ψ →
      Tendsto (u ∘ ψ) atTop (𝓝 y) → ∀ n, Below (u n) y := by
    intro y ψ hψ hy n f hf
    apply ge_of_tendsto (((av_ct hf.ct).tendsto y).comp hy)
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop n)] with m hm
    exact rounds_progress P hl n (ψ m) hm i f hf
  refine ⟨x,isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => Set.mem_univ _) ?_⟩
  intro y _ hy
  obtain ⟨ψ,hψ,hz⟩ := hy.tendsto_subseq
  apply Below.antisymm
  · intro f hf
    exact le_of_tendsto (((av_ct hf.ct).tendsto y).comp hz)
      (Eventually.of_forall fun m => sub hφ hx (ψ m) f hf)
  · intro f hf
    exact le_of_tendsto (((av_ct hf.ct).tendsto x).comp hx)
      (Eventually.of_forall fun m => sub hψ hz (φ m) f hf)

def outcome (P : Scheme A R) (W : ℝ → Rate Bool) (N w : ℕ) (h : ℝ) : Chain N w :=
  if hw : w = 0 then fun _ => perfect
  else
    let _ : NeZero w := ⟨hw⟩
    fun i => limUnder atTop (fun n => rounds P (W h) N w n i)

theorem ordered_outcome (W : ℝ → Rate Bool) (g : Path P W)
    (N w : ℕ) {h s : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hle : h ≤ s) (i) :
    Below (outcome P W N w s i) (outcome P W N w h i) := by
  by_cases hw : w = 0
  · simp only [outcome,dite_eq_left hw]
    exact Below.refl _
  have : NeZero w := ⟨hw⟩
  simp only [outcome,dite_eq_right hw]
  intro f hf
  exact le_of_tendsto_of_tendsto (((av_ct hf.ct).tendsto _).comp
    (coupled_limit P (g.channel s hs) i))
    (((av_ct hf.ct).tendsto _).comp (coupled_limit P (g.channel h hh) i))
    (Eventually.of_forall fun n => rounds_order P (g.channel s hs) (g.channel h hh)
      (g.ordered h hh s hs hle) n i f hf)
end Stability.Coupled
end Codes.Density


namespace Codes.Density.Stability.Coupled
variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)
variable {L Q : Rate Bool} {N w : ℕ}

theorem ordering (W : ℝ → Rate Bool) (g : Path P W) :
    Ordered (outcome P W) := by
  intro N w h hh s hs hle ok i
  have hv := ordered_outcome P W g N w hh hs hle i
  rw [ok i] at hv
  exact perfect_maximal hv

theorem window_var [NeZero w] (i : Fin (2*N)) :
    Varies (fun x : Chain N w => window P x i) := by
  intro Z _ a f ha hf
  change Continuous fun z => (Selection.Dist.uniform (Fin w)).E
    (fun j => P.feed (a z ⟨i.val+j.val,by omega⟩) (f z))
  refine Selection.Dist.continuous_E continuous_const (fun j => P.feed_var ?_ hf)
  exact (continuous_apply _).comp ha

theorem step_ct [NeZero w] (hl : Chan L 2) :
    Continuous (step P L : Chain N w → Chain N w) := by
  apply continuous_pi
  intro i
  apply lawSum_ct
  intro s
  split
  · rename_i h
    let a : Fin (2*N) := ⟨i.val-s.val,h.2⟩
    change Continuous fun x : Chain N w => response P L x a
    apply lawSum_ct
    intro b
    exact varying_out (G:=fun x : Chain N w => L ⋆ₛ copies (window P x a) (P.v b - 1))
      (both_var (G:=fun _ => L) (H:=fun x => copies (window P x a) (P.v b - 1)) hl.fixed
        (stack_var (G:=fun x (_ : Fin (P.v b - 1)) => window P x a) fun _ => window_var P a))
      (fun x => hl.both (stack_chan (by norm_num : (1:ℝ) ≤ 2) fun _ => window_chan P x a))
      continuous_const
  · exact continuous_const

theorem fixed_outcome (W : ℝ → Rate Bool) [NeZero w] (h : ℝ) (hw : Chan (W h) 2) :
    step P (W h) (outcome P W N w h) = outcome P W N w h := by
  have hl : Tendsto (rounds P (W h) N w) atTop (𝓝 (outcome P W N w h)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [outcome,dite_eq_right (NeZero.ne _)]
    exact coupled_limit P hw i
  apply tendsto_nhds_unique ((step_ct P hw).tendsto _ |>.comp hl)
  apply (hl.comp (tendsto_add_atTop_nat 1)).congr'
  exact Eventually.of_forall fun n => Function.iterate_succ_apply' _ _ _
end Codes.Density.Stability.Coupled

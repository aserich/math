module
public import OddSpin.Evaluate

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Proposition 12.3 for actual minimizing equilibria

There is no uniform cutoff on the number of paths. The norm calculation
gives projection simultaneously in all coordinates, after which each
fixed moment can be sampled on positive partition cylinders.
-/
open Set OneStep Moment
variable {k : ℕ} {a c : ℝ} {x y : Box forest}

lemma tiny_eventually : ∀ᶠ a : ℝ in 𝓝[>] 0, Tiny a := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/256)).filter_mono nhdsWithin_le_nhds] with a ha hb
  exact ⟨ha,hb⟩

lemma R_congr (hc : 0 ≤ c) (ha : Tiny a) (hx : x ∈ domain) (hy : y ∈ domain)
    (he : Same x y) : Same (R c a x) (R c a y) := by
  obtain ⟨u,h⟩ := hx.2.2
  exact unique_limit (fun n => ((u n).out_mem c ha).1) (mark hc ha hx).1 (mark hc ha hy).1
    ((solution_graph hc ha hx).out_limit hc h)
    ((solution_graph hc ha hy).out_limit hc (h.same he))

def Solution (k : ℕ) (c a : ℝ) (x : Box forest) :=
  Same (R c a (x^k)) x ∧ Chosen domain (game k c a (S c a)) x (x^k)

def LeastFixed (k : ℕ) (c a : ℝ) (x : Box forest) :=
  x ∈ domain ∧ Same (R c a (x^k)) x ∧
    ∀ y ∈ domain, Same (R c a (y^k)) y →
      game k c a (S c a) x (x^k) ≤ game k c a (S c a) y (y^k)

lemma Solution.transfer (h : Solution k c a x) (hc : 0<c) (ha : Tiny a) (hk : 0<k)
    (hy : y ∈ domain) (he : Same x y) : LeastFixed k c a y := by
  have hh := R_congr hc.le ha h.2.right (domain_pow hy k hk) (he.pow k)
  refine ⟨hy,hh.symm.trans (h.1.trans he),?_⟩
  intro z hz hf
  obtain ⟨w,hw,hl⟩ := h.2.best _ hz
  rw [← diag_congr hc.le ha hk h.2.left hy he]
  exact hl.trans (strict_touch hc ha hk hz hf hw).1

lemma localize (A : Heat.Reference k) (hk : 2≤k)
    (u : ℝ → Box forest) (hu : ∀ᶠ a in 𝓝[>] 0, Solution k A.c a (u a)) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun a => (A.mark (pair (u a))).val) (𝓝[>] 0) (𝓝 A.m.val) ∧
      ∀ᶠ a in 𝓝[>] 0, 0 ≤ δ a ∧ Near (u a) (A.mark (pair (u a))).val A.q (δ a) := by
  let C := max (max (3*A.c/2) (errCoeff A.c)) (32768*A.c)
  have hc := A.hc
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  apply locate_of_weak A (by omega) arena time_modulus hC (V:=S A.c) (U:=R A.c)
  filter_upwards [hu,tiny_eventually] with a h ha
  refine ⟨⟨fun _ h' => mark hc.le ha h', h.1,tangent hc ha,h.2,game_regular hc.le ha k⟩,
    completed_cost hc ha ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  intro w hw he
  exact (test_reference A (by omega) ha w hw he).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

lemma choose_eventually {α β : Type} {l : Filter α} [l.NeBot] {P : α → β → Prop}
    (h : ∀ᶠ i in l, ∃ b, P i b) : ∃ f : α → β, ∀ᶠ i in l, P i (f i) := by
  classical
  obtain ⟨_,b,_⟩ := h.exists
  let f (i : α) := if hp : ∃ b, P i b then hp.choose else b
  refine ⟨f,h.mono fun i hi => ?_⟩
  dsimp only [f]
  rw [dite_eq_left hi]
  exact hi.choose_spec

theorem project_one (A : Heat.Reference k) (hk : 2≤k)
    (u : ℝ → Box forest) (hu : ∀ᶠ a in 𝓝[>] 0, Solution k A.c a (u a)) :
    ∃ (m : ℝ → ℝ) (z : ℝ → Directing),
      m = (fun a => (A.mark (pair (u a))).val) ∧
      Tendsto m (𝓝[>] 0) (𝓝 A.m.val) ∧
      (∀ᶠ a in 𝓝[>] 0, m a ∈ Ioo (0:ℝ) 1 ∧
        Same (u a) (proj (forestCut (m a)) (m a) (u a)) ∧
        Same (u a) (symmetric (m a) (z a))) ∧
      ∀ j, 1 ≤ j → Tendsto (fun a => error (Tree.generate (z a)) (gaussianMoment A.m A.v) j)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨δ,hd,ht,he⟩ := localize A hk u hu
  let m := fun a => A.mark (pair (u a))
  have hm := ht.eventually (isOpen_Ioo.mem_nhds A.hm)
  have hf : ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ f g,
      Chord (k+1) A.c a (m a) A.q A.v (δ a) (testError A.c) (A.c*73728)
        (forestCut (m a)) (R A.c a) f g (u a) := by
    filter_upwards [hu,he,hm,tiny_eventually] with a h h' hm' ha
    exact has_chord A hk ha h.2.left h.1 hm' h'.1 h'.2 (projected_mem hm' h.2.left)
      (project_response A.hc.le ha hm' h.2.left (by omega))
  obtain ⟨f,hf'⟩ := choose_eventually hf
  obtain ⟨g,hg⟩ := choose_eventually hf'
  obtain ⟨z,hz⟩ := choose_eventually ((hu.and hm).mono fun _ h => project_mark h.1.2.left h.2)
  have hs : Sampling (k+1) A.v (fun a => (m a).val) δ (fun a => Tree.generate (z a))
      (fun a => forestCut (m a)) (R A.c) u := by
    intro j hj l hl
    refine ⟨cylinderCost A.c (j*l-1),?_⟩
    filter_upwards [hu,hm,hz,he,tiny_eventually] with a h hm' hz' h' ha
    exact read_cylinder A hk ha h.2.left hm' h'.1 h'.2 _ hz' hj hl.1
  have hc := A.hc
  obtain ⟨hpr,hb⟩ := projection_and_moments (by omega) hc.le ⟨A.hq.1.le,A.hq.2.le⟩
    A.hm A.hv A.stable (by unfold testError;positivity) (by positivity) ht hd
    (he.mono fun _ h => h.1) hg hs
  refine ⟨_,z,rfl,ht,?_,hb⟩
  filter_upwards [hm,hpr,hz] with a hm' hp hz'
  exact ⟨hm',hp,hp.trans hz'⟩


end
end OddSpin.Layer

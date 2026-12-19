module
public import OddSpin.SignalLevel

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Decomposing one independent increment at every level
The number of insertions used here is allowed to depend on the mesh.
The final estimates will be transferred back by comparison at fixed mesh. -/
open Real Heat Set OneStep
variable {ms : List ℝ} {a m t c : ℝ} {n : ℕ} {w : ℝ → ℝ}

lemma constant_fuse (s : Rises ms) (a x b y d : ℝ) :
    fuse ms (s.chain a 1 x b) (constantExp ms y d) = s.chain a 1 (x+y) (b+d) := by
  induction s generalizing x b with
  | nil => exact exponential_add ..
  | push m q s ih =>
    simp only [Rises.chain,constantExp,fuse_node]
    apply Law.eq (by simp) (by simp)
    intro f
    simp only [Law.bind₂_avg,Law.point_avg,Law.map_avg,ih]
    apply Law.congr; intro i
    ring_nf

lemma plus_signs (m q : Coeff) (s : Rises ms) (a : ℝ) :
    fuse (m.val::ms) (Law.point (s.chain a 1 0 0)) (signPair m ms (stepSize a q)) =
      (s.push m q).chain a 1 0 0 := by
  rw [Rises.chain,signPair,fuse_node]
  apply Law.eq (by simp) (by simp)
  intro f
  simp only [Law.bind₂_avg,Law.point_avg,Law.map_avg,constant_fuse,zero_add,
    Nat.cast_one,one_mul]

inductive Builds (ha : Tiny a) (ms : List ℝ) : ℕ → Hier ms → (ℝ → ℝ) → Prop where
  | start : Builds ha ms 0 (Kernel.unit ms) (fun _ => 0)
  | next {n : ℕ} {x y : Hier ms} {w : ℝ → ℝ} (prev : Builds ha ms n x w)
      (v : Trial ms) (z : ℝ → ℝ) (hv : mean v sign = 0)
      (hp : encode ha.abs ms v = y)
      (hn : encode (t:=-a) (by rw [abs_neg]; exact ha.abs) ms v = y)
      (hz : ∀ t ∈ Ico (0:ℝ) 1, |twice v t-z t| ≤ 2*a^2) :
      Builds ha ms (n+1) (fuse ms x y) (fun t => z t+w t)

lemma Builds.wait {ha : Tiny a} {x : Hier ms} (b : Builds ha ms n x w)
    (hm : m ≤ 1) (ho : Allowed (ms++[1])) :
    Builds ha (m::ms) n (Law.point x) (fun t => if m ≤ t then w t else 0) := by
  induction b with
  | start =>
    simp only [ite_self]
    exact Builds.start
  | @next n x y w prev v z hv hp hn hz ih =>
    have hf : Law.point (fuse ms x y) =
        fuse (m::ms) (Law.point x) (Law.point y) := by
      rw [fuse_node]
      apply Law.eq (by simp) (by simp)
      intro f; simp
    have he : (fun t => if m ≤ t then z t+w t else 0) =
        fun t => (if m ≤ t then z t else 0)+(if m ≤ t then w t else 0) := by
      funext t; split <;> simp
    rw [hf,he]
    refine Builds.next ih (delay m v) _ (by rw [delay_mean,hv])
      (by rw [encode_delay,hp]) (by rw [encode_delay,hn]) ?_
    intro r hr
    rw [delay_twice hm v hv r ho]
    split
    · exact hz r hr
    simp; positivity

theorem Rises.builds (s : Rises ms) (ha : Tiny a) (ho : Levels c (ms++[1])) :
    Builds ha ms ms.length (s.chain a 1 0 0) s.up := by
  induction s generalizing c with
  | nil =>
    rw [chain,exponential_zero]
    exact Builds.start
  | @push m q ms s ih =>
    have hg : Levels m.val (ms++[1]) := ho.2
    have b := (ih hg).wait m.property.2 hg.ok
    have hw : (fun t => if m.val≤t then s.up t else 0) = s.up := by
      funext t; split
      · rfl
      next h => exact (s.before fun j hj => (lt_of_not_ge h).trans_le (levels_ge hg _ hj)).symm
    rw [hw] at b
    let h := stepSize a q
    let r := smallPol a h
    have hr : |r| ≤ 1 := smallPol_abs ha (stepSize_small ha q)
    have he : a*r = tanh h := mul_div_cancel₀ _ ha.1.ne'
    rw [← plus_signs,List.length_cons]
    refine Builds.next b (revealAt m ms r) (fun t => if m.val≤t then q.val else 0)
      (reveal_mean _ _ hr) (encode_reveal _ _ _ hr he) (reveal_flip ha.abs hr he _ _) ?_
    intro t ht
    rw [reveal_twice ho.ok hr ht.2]
    split
    · exact smallPol_gap ha q
    simp; positivity


end
end OddSpin.Layer

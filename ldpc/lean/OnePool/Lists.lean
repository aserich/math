module
public import OnePool.DegreeCounts

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

/-- Arbitrary finite lists, with explicit naming of each half-edge.
Different bits can have the same degree but different channel labels. -/
structure Lists {A R : Type} (V : A → ℕ) (K : R → ℕ) where
  d : ℕ
  m : ℕ
  k : ℕ
  [hd : NeZero d]
  [hk : NeZero k]
  a : Fin d → A
  r : Fin m → R
  v : Fin k → Fin d
  w : Fin k → Fin m
  vl : ∀ i, (atCheck v i).card = V (a i)
  wl : ∀ l, (atCheck w l).card = K (r l)

attribute [instance] Lists.hd Lists.hk

/-- Node proportions and check counts *per bit*, with exact edge balance. -/
structure Counts {A R : Type} [Fintype A] [Fintype R] (V : A → ℕ) (K : R → ℕ) where
  p : Selection.Dist A
  c : R → ℝ
  nn : ∀ r, 0 ≤ c r
  pos : 0 < p.E (fun i => (V i:ℝ))
  balance : ∑ r, c r * (K r:ℝ) = p.E (fun i => (V i:ℝ))

variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}
namespace Counts
variable (C : Counts V K)
def mean := C.p.E (fun i => (V i:ℝ))
def edge : Selection.Dist R :=
  ⟨fun r => C.c r * K r / C.mean,fun r =>
    div_nonneg (mul_nonneg (C.nn _) (by positivity)) C.pos.le,by
    rw [← sum_div,C.balance];exact div_self C.pos.ne'⟩
def data : Scheme A R := ⟨C.p,C.edge,V,fun r => K r - 1,C.pos⟩
def Approaches (F : ℕ → Counts V K) :=
  (∀ a, Tendsto (fun n => (F n).p a) atTop (𝓝 (C.p a))) ∧
   ∀ r, Tendsto (fun n => (F n).c r) atTop (𝓝 (C.c r))
end Counts

open scoped Classical
def freq {X : Type} [Fintype X] (g : X → R) (n : ℕ) (r : R) :=
  ((univ.filter fun i => g i = r).card:ℝ) / n

theorem freq_sum {X : Type} [Fintype X] (g : X → R) (n : ℕ) (f : R → ℝ) :
    ∑ r, freq g n r * f r = (∑ i, f (g i)) / n := by
  classical
  unfold freq
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [← sum_fiberwise univ g (fun i => f (g i))]
  refine congrArg (· / (n:ℝ)) (sum_congr rfl fun r _ => ?_)
  rw [sum_congr rfl (show ∀ j ∈ univ.filter (fun i => g i = r), f (g j) = f r from
    fun _ hj => congrArg f (mem_filter.mp hj).2),sum_const,nsmul_eq_mul]

namespace Lists
variable (D : Lists V K) (L : A → Rate Bool)
def bits : Selection.Dist A := (Selection.Dist.uniform (Fin D.d)).image D.a
omit [Fintype R] in
theorem bits_eq (f : A → ℝ) : D.bits.E f = (∑ i, f (D.a i)) / D.d := by
  rw [bits,Selection.Dist.image_E,Selection.Dist.uniform_E,Fintype.card_fin]

omit [Fintype R] in
theorem bits_sum : D.bits.E (fun a => (V a:ℝ)) = (D.k:ℝ)/D.d := by
  rw [bits,Selection.Dist.image_E]
  simpa only [D.vl] using deg_sum D.v

omit [Fintype A] [Fintype R] in
theorem checks_sum : (∑ l, (K (D.r l):ℝ)) = D.k := by
  simpa [D.wl] using (by_degree D.w (fun _ => 1)).symm

def counts : Counts V K where
  p := D.bits
  c := freq D.r D.d
  nn _ := div_nonneg (by positivity) (by positivity)
  pos := by
    have hd := NeZero.pos D.d
    have hk := NeZero.pos D.k
    rw [bits_sum]; positivity
  balance := by rw [freq_sum,bits_sum,checks_sum]

theorem edge_sum (f : R → ℝ) :
    D.counts.edge.E f = (Selection.Dist.uniform (Fin D.k)).E (fun j => f (D.r (D.w j))) := by
  have hd := NeZero.pos D.d
  have hk := NeZero.pos D.k
  have he : D.counts.mean = (D.k:ℝ)/D.d := D.bits_sum
  have hw := freq_sum D.r D.d (fun r => K r * f r)
  rw [Selection.Dist.uniform_E,Fintype.card_fin,by_degree D.w (fun i => f (D.r i))]
  simp only [D.wl]
  change (∑ r, freq D.r D.d r * K r / D.counts.mean * f r) = _
  simp only [div_mul_eq_mul_div,← sum_div,mul_assoc,he]
  rw [hw]; field_simp


def profile := typed D.v D.w (L ∘ D.a)

theorem feed_eq (x : Belief) :
    D.counts.data.feed x = (scheme D.v D.w).feed x := by
  funext f
  change D.counts.edge.E (fun r => send (K r-1) x f) =
    ((Selection.Dist.uniform (Fin D.k)).image D.w).E
      (fun r => send ((atCheck D.w r).card-1) x f)
  rw [edge_sum,Selection.Dist.image_E]
  simp only [D.wl]

theorem same_mean : D.counts.data.mean = (scheme D.v D.w).mean :=
  D.bits_sum.trans (scheme_mean D.v D.w).symm

theorem same_adjust (x : Belief) :
    D.counts.data.adjust x = (scheme D.v D.w).adjust x := by
  rw [Scheme.adjust,Scheme.adjust,D.same_mean]
  apply congrArg ((scheme D.v D.w).mean * ·)
  change D.counts.edge.E (fun r => OnePool.correction x (K r-1+1) / ((K r-1:ℕ)+1:ℝ)) =
    ((Selection.Dist.uniform (Fin D.k)).image D.w).E
      (fun r => OnePool.correction x ((atCheck D.w r).card-1+1) /
        (((atCheck D.w r).card-1:ℕ)+1:ℝ))
  rw [D.edge_sum,Selection.Dist.image_E]
  simp only [D.wl]

theorem charge (x : Belief) : functional (D.profile L) x = D.counts.data.bethe L x := by
  rw [profile,functional_eq,Scheme.bethe,Scheme.bethe,D.same_adjust]
  apply congrArg (· + (scheme D.v D.w).adjust x)
  rw [Scheme.sites,Scheme.sites]
  change (Selection.Dist.uniform (Fin D.d)).E _ = D.bits.E _
  rw [bits,Selection.Dist.image_E]
  refine Selection.Dist.eq _ fun i => ?_
  simp only [Scheme.root,D.feed_eq,Function.comp_apply]
  rw [show (scheme D.v D.w).v i = V (D.a i) from D.vl i]
  rfl

theorem step (x : Belief) (j : Fin D.k) :
    (D.profile L).step 1 (common _ x) j = D.counts.data.B L x := by
  rw [profile,update_eq,Scheme.B,Scheme.B]
  apply av_ext
  intro f hf
  rw [lawSum_av _ _ _ hf,lawSum_av _ _ _ hf]
  have hm := D.same_mean
  apply mul_left_cancel₀ D.counts.data.mean_pos.ne'
  rw [hm,Scheme.size_biased,← hm,Scheme.size_biased]
  change (Selection.Dist.uniform (Fin D.d)).E _ = D.bits.E _
  rw [bits,Selection.Dist.image_E]
  refine Selection.Dist.eq _ fun i => ?_
  simp only [Scheme.openSite,D.feed_eq,Function.comp_apply]
  rw [show (scheme D.v D.w).v i = V (D.a i) from D.vl i]
  rfl
end Lists
end Codes.Density

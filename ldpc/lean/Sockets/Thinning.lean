module
public import Sockets.Ascent

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

/- A way to round a profile without assuming persistence of fixed points.
   For one tag, let i range over all old owner sockets, with probabilities w.
   The new profile keeps a finite sublist at smaller weights v. Replace the
   residual by one kind of unobserved, degree-one variable. -/
variable {I Q : Type} [Fintype Q] {w v : I → ℝ} {a : Finset I}
  {p : Dist Q} {μ ν : Trial Q} {u z : I → Trial Q} {s : ℝ}

structure Thinned (μ : Trial Q) (w v : I → ℝ) (u : I → Trial Q)
    (a : Finset I) (s : ℝ) : Prop where
  old : ∀ f, Continuous f → HasSum (fun i => w i * av (u i) f) (av μ f)
  nonneg : ∀ i, 0 ≤ w i
  retain : ∀ i ∈ a, v i ∈ Set.Icc (0:ℝ) (w i)
  rest : s = 1 - ∑ i ∈ a, v i
  spare : 0 < s

namespace Thinned

theorem portion (h : Thinned μ w v u a s) {f : Dist Q → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    ∑ i ∈ a, v i * av (u i) f ≤ av μ f := by
  have he := h.old f hf
  have ha (i : I) := (av_mean (u i)).pos hf (fun q _ => hp q)
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h.retain i hi).2
    (ha i)).trans ((he.summable.sum_le_tsum a
      (fun i _ => mul_nonneg (h.nonneg i) (ha i))).trans_eq he.tsum_eq)

def remainder (μ : Trial Q) (v : I → ℝ) (u : I → Trial Q)
    (a : Finset I) (s : ℝ) (f : Dist Q → ℝ) :=
  (av μ f - ∑ i ∈ a, v i * av (u i) f) / s

theorem law (h : Thinned μ w v u a s) : UnitEval (remainder μ v u a s) where
  add := by
    intro f g hf hg
    simp only [remainder,av_add _ hf hg,mul_add,sum_add_distrib]
    ring
  left := by
    intro c f _
    simp only [remainder,av_left]
    rw [show (∑ i ∈ a, v i * (c * av (u i) f)) =
      c * ∑ i ∈ a, v i * av (u i) f by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    ring
  mono := by
    intro f g hf hg he
    have hh := h.portion (f := fun x => g x - f x) (hg.sub hf) (fun x => sub_nonneg.mpr (he x))
    simp only [av_sub _ hg hf,mul_sub,sum_sub_distrib] at hh
    exact div_le_div_of_nonneg_right (by linarith) h.spare.le
  one := by
    simp only [remainder,av_const,mul_one,← h.rest]
    exact div_self h.spare.ne'

theorem bary_of_law (μ : Trial Q) : ∃ p, Bary p μ := by
  let p := fun i : Q => av μ fun q => q i
  have hn : ∀ i, 0 ≤ p i := fun i => (av_mean μ).pos (Dist.continuous_apply i)
    fun q _ => q.nn i
  refine ⟨⟨p,hn,?_⟩,fun _ => rfl⟩
  unfold p
  rw [← (av_reg μ).sum univ (f := fun i (q : Dist Q) => q i)
    (fun i _ => Dist.continuous_apply i)]
  rw [show (fun q : Dist Q => ∑ i, q i) = (fun _ => 1) from funext fun q => q.2.2,
    av_const]

/-- The compensating prior is the missing barycenter divided by the missing
    mass. The retained posteriors may be degraded independently. -/
theorem fill (h : Thinned μ w v u a s) (hμ : Bary p μ) :
    ∃ r : Dist Q,
      (∀ j, s * r j = p j - ∑ i ∈ a, v i * av (u i) (fun q => q j)) ∧
      ∀ z : I → Trial Q, (∀ i ∈ a, Below (z i) (u i)) →
      ∀ ν : Trial Q, (∀ f, Continuous f →
        av ν f = s * f r + ∑ i ∈ a, v i * av (z i) f) → Below ν μ := by
  obtain ⟨η,he⟩ := h.law.represent
  obtain ⟨r,hr⟩ := bary_of_law η
  have hid (f : Dist Q → ℝ) (hf : Continuous f) :
      s * av η f = av μ f - ∑ i ∈ a, v i * av (u i) f := by
    have hη : av η f = remainder μ v u a s f := he f hf
    rw [hη,remainder,mul_div_cancel₀ _ h.spare.ne']
  refine ⟨r,fun j => ?_,fun z hz ν hv f hf => ?_⟩
  · rw [← hr j,← hμ j]
    exact hid _ (Dist.continuous_apply j)
  rw [hv f hf.ct]
  refine (add_le_add (mul_le_mul_of_nonneg_left (bary_jensen hr hf) h.spare.le)
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hz i hi _ hf) (h.retain i hi).1)).trans ?_
  rw [hid f hf.ct,sub_add_cancel]

end Thinned


/-- Rounding factor frequencies down and adding unary null channels
    degrades the incoming experiment. No lower bound on entries is needed. -/
theorem thin_channel {K L : Rate Q} {U : I → Rate Q} {b : ℝ}
    (hw : HasSum w 1) (hn : ∀ i, 0 ≤ w i) (hv : ∀ i ∈ a, v i ∈ Set.Icc (0:ℝ) (w i))
    (hU : ∀ i, Chan (U i) b)
    (hK : ∀ f, ConeTest f → HasSum (fun i => w i * U i f) (K f))
    (hL : ∀ f, ConeTest f →
      L f = (1-∑ i ∈ a, v i) * skipObs f + ∑ i ∈ a, v i * U i f) :
    Finer L K := by
  intro f hf
  let c := skipObs f
  have pos (i) : 0 ≤ U i f - c := sub_nonneg.mpr ((hU i).base _ hf)
  have he : HasSum (fun i => w i * (U i f - c)) (K f - c) := by
    simpa only [mul_sub,one_mul] using (hK _ hf).sub (hw.mul_right c)
  have hh : ∑ i ∈ a, v i * (U i f - c) ≤ K f - c :=
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hv i hi).2
      (pos i)).trans ((he.summable.sum_le_tsum a
        (fun i _ => mul_nonneg (hn i) (pos i))).trans_eq he.tsum_eq)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hh
  rw [hL f hf]
  dsimp only [c] at hh
  linarith

/-- If each class in the rounded system has this retained part and
    residual prior, the original fixed law gives a lower bound on the new
    fixed-point maximum. There is no assumption of a nearby fixed point. -/
theorem Maximum.thinned {S : Type} [Fintype S] {k : ℕ} {M : Model S Q k} {b c : ℝ}
    {x : Exposure Q k} (h : Maximum M x c) (l : Sound M b) (hx : Allowed x b)
    (ξ : Fin k → Trial Q) (p : Fin k → Dist Q) (hξ : ∀ j, Bary (p j) (ξ j))
    (a : Fin k → Finset I) (w v : Fin k → I → ℝ) (u z : Fin k → I → Trial Q)
    (r : Fin k → Dist Q) (s : Fin k → ℝ)
    (ht : ∀ j, Thinned (ξ j) (w j) (v j) (u j) (a j) (s j))
    (hz : ∀ j, ∀ i ∈ a j, Below (z j i) (u j i))
    (hr : ∀ j t, s j * r j t = p j t - ∑ i ∈ a j, v j i * av (u j i) (fun q => q t))
    (hu : ∀ j f, Continuous f → av (B M x ξ j) f = s j * f (r j) +
      ∑ i ∈ a j, v j i * av (z j i) f) : J M x ξ ≤ c := by
  refine h.comparable l hx (Or.inr fun j => ?_)
  obtain ⟨y,hy,hv⟩ := (ht j).fill (hξ j)
  have he : y = r j := Selection.Dist.ext fun t =>
    mul_left_cancel₀ (ht j).spare.ne' ((hy t).trans (hr j t).symm)
  exact hv _ (hz j) _ (he.symm ▸ hu j)


/-- Count a type once per occurrence of this tag. All occurrences of a type
    thus use the same integer. Use one more than the floor for the total. -/
def share (N : ℕ) (c x : ℝ) :=
  (⌊(N:ℝ) * x⌋₊:ℝ) / ((⌊(N:ℝ) * c⌋₊:ℝ)+1)

theorem share_bounds {c : ℝ} (hc : 0 < c) (hw : HasSum w c)
    (hn : ∀ i, 0 ≤ w i) (a : Finset I) (N : ℕ) :
    (∀ i, share N c (w i) ∈ Set.Icc (0:ℝ) (w i/c)) ∧
    ∑ i ∈ a, share N c (w i) < 1 := by
  let d := (⌊(N:ℝ) * c⌋₊:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  have he : N * c < d := Nat.lt_floor_add_one _
  have hx (i) : (⌊(N:ℝ)*w i⌋₊:ℝ) ≤ N * w i :=
    Nat.floor_le (mul_nonneg (by positivity) (hn i))
  constructor
  · intro i
    refine ⟨div_nonneg (by positivity) hd.le,(div_le_div_iff₀ hd hc).mpr ?_⟩
    calc
      _ ≤ N * w i * c := mul_le_mul_of_nonneg_right (hx i) hc.le
      _ = w i * (N * c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he.le (hn i)
  unfold share
  rw [← sum_div,div_lt_one hd]
  have hs : ∑ i ∈ a, w i ≤ c :=
    (hw.summable.sum_le_tsum a fun i _ => hn i).trans_eq hw.tsum_eq
  exact lt_of_le_of_lt (sum_le_sum fun i _ => hx i)
    ((by rw [← mul_sum];exact mul_le_mul_of_nonneg_left hs (by positivity) :
      ∑ i ∈ a, (N:ℝ) * w i ≤ N*c).trans_lt he)

theorem Thinned.rounded {c : ℝ} (hc : 0 < c) (hw : HasSum w c)
    (hn : ∀ i, 0 ≤ w i) (a : Finset I) (N : ℕ)
    (hm : ∀ f, Continuous f → HasSum (fun i => (w i/c) * av (u i) f) (av μ f)) :
    Thinned μ (fun i => w i/c) (fun i => share N c (w i)) u a
      (1-∑ i ∈ a, share N c (w i)) := by
  obtain ⟨hu,hl⟩ := share_bounds hc hw hn a N
  exact ⟨hm,fun i => div_nonneg (hn i) hc.le,fun i _ => hu i,rfl,sub_pos.mpr hl⟩

end
end Sockets


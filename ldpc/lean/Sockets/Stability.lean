module
public import Sockets.Retained

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Trial (Config S n)}
  {J : Type} [Fintype J] [DecidableEq J] {T : I → Dist (Wire n k)}
variable [DecidableEq Y] {hA : (free A).Nonempty} {s : I → Wire n k}

variable [Fintype Q] [Nonempty S] {h η : ℝ} {μ ν : Fin k → Trial Q} {w : I → Wire n k}
  {G : Rate (S × (I → Q))} {f : (Fin k → Trial Q) → Dist (I → Q) → ℝ}
  {U : (Fin k → Trial Q) → Dist S → ℝ}

variable [NeZero n] [NeZero N] {q' : Dist (Config S (n+1))} {x : Wire n k}

variable {T : Sheet Q k (n+1)} {hT : (free T).Nonempty}
  {φ : Design n tag → Design (n+1) tag}

omit [NeZero n] [NeZero N] in
theorem Ready.move_small (l : Ready M tag b) (g : Block G a) (d : ℕ)
    (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) →
      ∀ A : Sheet Q k n, Legal A b → δ*n ≤ (free A).card →
        ∀ (hA : (free A).Nonempty) (s : I → Wire n k),
          Function.Injective s → (∀ i, (s i).1 ∈ free A) →
          traceLaw M tag A N s G (displacement M hA d) ≤ ε := by
  obtain ⟨η,hη,_,hk⟩ := thin (show 0 < ε/2 by positivity) (Nat.cast_nonneg (α := ℝ) k)
  have he' : (k:ℝ)*η ≤ ε/2 := by linarith
  filter_upwards [l.fits hδ hh hη (shiftFee_ct M.prior g k),
    limit_subsample hδ (reciprocal_small (d + 2*(k:ℝ)*Fintype.card I)
      (show 0 < ε/2 by positivity))] with n hu hv _ N _ hN A v hz hA s hi hd
  refine (l.displacement_bound v hA g hi hd hz hη.le (hu N hN) d).trans ?_
  linarith [hv _ hz]

def StableTest (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) [NeZero n] (N d : ℕ)
    (b δ ε : ℝ) (G : Rate (S × (I → Q))) (U : (Fin k → Trial Q) → Dist S → ℝ) :=
  ∀ (A : Sheet Q k n) (T : Sheet Q k (n+1)), Legal A b → δ*n ≤ (free A).card →
    ∀ (hA : (free A).Nonempty) (hT : (free T).Nonempty) (s : I → Wire n k),
      Function.Injective s → (∀ i, (s i).1 ∈ free A) →
      ∀ φ : Design n tag → Design (n+1) tag, Retained A T φ d →
        |traceLaw M tag A N s G (updatedTest M hT φ U) -
          sampled M tag hA N (Prod.snd ∘ s) (rootLook M.prior G U)| ≤ ε

omit [NeZero n] [NeZero N] in
/-- Stability is proved with an extra posterior coordinate in the panel.
    No continuity of graph fixed points is needed. -/
theorem Ready.stable (l : Ready M tag b) (g : Block G a) (hu : Continuous (Function.uncurry U))
    (d : ℕ) (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) →
      StableTest M tag n N d b δ ε G U := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨C,hC,hc⟩ := matched_modulus hu he'
  obtain ⟨η,hη,_,hc'⟩ := thin he' hC
  filter_upwards [l.move_small g d hδ hh hη,l.fits hδ hh he' (rootLook_ct M.prior g hu)]
    with n ha hf _ N _ hN A T v hz hA hT s hi hd φ r
  have ht := l.trace_atomic v N s g
  have hx := hf N hN A v hz hA s hi hd
  rw [← l.frozen_eq v hA s g hu] at hx
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add ?_ hx) (show 2*(ε/3) + ε/3 ≤ ε by linarith))
  rw [abs_sub_comm,← ht.sub]
  have hw (z : Record S n tag) :
      |frozen M hA U z - updatedTest M hT φ U z| ≤ ε/3 + C * displacement M hA d z :=
    hc (r.matched M hA hT z) (z.2.2.image fresh)
  refine (ht.abs_le _).trans ((ht.mono hw).trans ?_)
  rw [ht.add,ht.const,ht.left]
  linarith [mul_le_mul_of_nonneg_left (ha N hN A v hz hA s hi hd) hC]

end
end Sockets


module
public import Sockets.Partial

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

structure Retained (A : Sheet Q k n) (T : Sheet Q k (n+1))
    (φ : Design n tag → Design (n+1) tag) (d : ℕ) : Prop where
  size : (free T).card ≤ (free A).card
  common : ∃ Z : Finset (Fin n), (free A \ Z).card ≤ d ∧ ∀ r ∈ Z,
    r.succ ∈ free T ∧ ∀ (e : Design n tag) j, (φ e).val (r.succ,j) = liftSlot (e.val (r,j))

def renewed (M : Model S Q k) (hT : (free T).Nonempty)
    (φ : Design n tag → Design (n+1) tag) (z : Record S n tag) :=
  population M hT (φ z.1) z.2.2

omit [NeZero n] [Nonempty S] in
theorem Retained.trim (r : Retained A T φ d) (M : Model S Q k)
    (hA : (free A).Nonempty) (hT : (free T).Nonempty)
    (z : Record S n tag) (i : Fin k) {f : Dist Q → ℝ} (hf : Continuous f)
    (hC : 0 ≤ C) (hc : ∀ p, |f p| ≤ C) :
    |(target tag hA i).E (fun x => f (cell M z.2.2 (liftSlot (z.1.val x)))) -
      av (renewed M hT φ z i) f| ≤ 2*C * (d * ((free A).card:ℝ)⁻¹) := by
  obtain ⟨Z,hz,hh⟩ := r.common
  rw [renewed,population_av _ _ _ _ _ hf,target_E,target_E]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) (by positivity : 0 ≤ ((free A).card:ℝ)⁻¹))
    (by positivity))
  refine partial_lottery hA hT r.size Z (e := Fin.succ) (Fin.succ_injective _)
    (fun x hx => (hh x hx).1)
    (fun _ => (routes tag i).abs_bound fun _ => hc _)
    (fun _ => (routes tag i).abs_bound fun _ => hc _) ?_
  intro x hx
  exact (routes tag i).eq fun j => by rw [(hh x hx).2]

omit [NeZero n] [Nonempty S] in
theorem Retained.matched (r : Retained A T φ d) (M : Model S Q k)
    (hA : (free A).Nonempty) (hT : (free T).Nonempty) (z : Record S n tag) :
    Matched (population M hA z.1 z.2.1) (renewed M hT φ z) (displacement M hA d z) := by
  have hn := sum_nonneg (s := univ) (fun i _ => moves_nn M hA z i)
  have hd : 0 ≤ (d:ℝ)*((free A).card:ℝ)⁻¹ := by positivity
  refine ⟨add_nonneg hd hn,?_⟩
  intro i f hf C hC hc a ha ε _ hu
  rw [population_av M _ _ _ _ hf]
  have hi := r.trim M hA hT z i hf hC hc
  have he : |(target tag hA i).E (fun x => f (cell M z.2.1 (z.1.val x))) -
      (target tag hA i).E (fun x => f (cell M z.2.2 (liftSlot (z.1.val x))))| ≤
      ε + a*moves M hA z i :=
    E_error _ (h := fun x => movement M x z) fun _ => hu _ _
  refine (abs_sub_le _ _ _).trans ((add_le_add he hi).trans ?_)
  have hx := single_le_sum (f := moves M hA z) (fun j _ => moves_nn M hA z j) (mem_univ i)
  unfold displacement
  linarith [mul_le_mul_of_nonneg_left hx ha,mul_nonneg ha hd,mul_nonneg hC hn]

def updatedTest (M : Model S Q k) (hT : (free T).Nonempty)
    (φ : Design n tag → Design (n+1) tag) (U : (Fin k → Trial Q) → Dist S → ℝ)
    (z : Record S n tag) :=
  U (renewed M hT φ z) (z.2.2.image fresh)

end
end Sockets


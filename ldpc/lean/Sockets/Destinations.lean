module
public import Sockets.Owners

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

omit [DecidableEq Y] in
theorem map_perm_at {X : Type} [Fintype X] (q : Dist X) (e : Equiv.Perm X) (x : X) :
    q.image e x = q (e.symm x) := by
  classical
  rw [Dist.image_indicator]
  simp [mul_ite,← Equiv.eq_symm_apply]

omit [DecidableEq Y] in
theorem image_first (p : Dist (Wire n k)) (z : Fin n) :
    p.image Prod.fst z = ∑ i, p (z,i) := by
  rw [Dist.image_indicator,Fintype.sum_prod_type,sum_comm]
  simp [mul_ite]

def available (hA : (free A).Nonempty) (e : Design n tag) (i : Fin k) :=
  (target tag hA i).image e.val

def draws (hA : (free A).Nonempty) (e : Design n tag) (c : I → Fin k) :=
  joint fun i => available hA e (c i)

theorem draws_E (hA : (free A).Nonempty) (e : Design n tag) (c : I → Fin k)
    (f : (I → Wire n k) → ℝ) :
    (draws hA e c).E f =
      (joint fun i => target tag hA (c i)).E fun w => f (e.val ∘ w) :=
  (joint_transform_E (fun i => target tag hA (c i)) (fun _ => e.val) f).symm

theorem available_E (hA : (free A).Nonempty) (e : Design n tag) (i : Fin k)
    (f : Wire n k → ℝ) :
    (available hA e i).E f = (target tag hA i).E fun x => f (e.val x) :=
  Dist.image_E _ _ _

theorem available_bound (hA : (free A).Nonempty) (e : Design n tag)
    (i : Fin k) (x : Wire n k) : available hA e i x ≤ ((free A).card:ℝ)⁻¹ := by
  rw [available,map_perm_at]
  exact target_bound _ _ _ _

theorem available_owner (hA : (free A).Nonempty) (e : Design n tag)
    (i : Fin k) (z : Fin n) :
    (available hA e i).image Prod.fst z ≤ k * ((free A).card:ℝ)⁻¹ := by
  rw [image_first]
  exact (sum_le_sum fun _ _ => available_bound hA e i _).trans_eq (by simp)

theorem free_draw' (hA : (free A).Nonempty) (hs : Function.Injective s)
    (hd : ∀ i, (s i).1 ∈ free A) (hc : 0 ≤ C)
    (G : Design n tag → (I → Wire n k) → ℝ) (hG : ∀ e v, |G e v| ≤ C)
    (hm : ∀ e σ : Design n tag, (∀ x, x.1 ∉ free A → σ.val x = x) → ∀ v, G (e*σ) v = G e v) :
    |(wireLaw n tag).E (fun e => G e (e.val ∘ s)) -
      (wireLaw n tag).E (fun e => (draws hA e (Prod.snd ∘ s)).E (G e))| ≤
      2*C * (Fintype.card I * (Fintype.card I*((free A).card:ℝ)⁻¹)) := by
  simp only [draws_E]
  exact free_draw hA hs hd hc _ hG hm

variable [NeZero n] [Fintype Q]

omit [Fintype Q] in
theorem owner_le (hA : (free A).Nonempty) (e : Design n tag) (i : Fin k)
    (hd : 0 < δ) (hs : δ*n ≤ (free A).card) (z : Fin n) :
    (available hA e i).image Prod.fst z ≤ (k/δ) * uni n z := by
  have he : uni n z = (n:ℝ)⁻¹ := by
    change (Fintype.card (Fin n):ℝ)⁻¹ = _
    rw [Fintype.card_fin]
  rw [he,div_eq_mul_inv,mul_assoc,← mul_inv]
  exact (available_owner hA e i z).trans (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (mul_pos hd (cast_pos n)) hs |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le) (by positivity))

def panelError (S : Type) [Fintype S] (k d N : ℕ) (δ : ℝ) :=
  ((k:ℝ)/δ)^d * factorError S d (pinError N)

theorem available_factor (r : WeakDep ρ (pinError N)) (M : Model S Q k)
    (hA : (free A).Nonempty) (e : Design n tag) (d : I → Fin k)
    (hd : 0 < δ) (hs : δ*n ≤ (free A).card) :
    (draws hA e d).E (fun w => av ρ (depart M w)) ≤ panelError S k (Fintype.card I) N δ :=
  port_factor r M (show 0 ≤ (k:ℝ)/δ by positivity) (T := fun i => available hA e (d i))
    fun _ => owner_le hA e _ hd hs

theorem panel_small (S : Type) [Fintype S] (k d : ℕ) (δ : ℝ) :
    Tendsto (fun N => panelError S k d N δ) atTop (𝓝 0) := by
  simpa only [mul_zero] using!
    (((pinError_small.const_mul (d:ℝ)).const_mul (Fintype.card (Config S d):ℝ)).const_mul
      (((k:ℝ)/δ)^d))
end
end Sockets


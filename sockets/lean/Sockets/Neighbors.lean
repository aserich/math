module
public import Sockets.Peak

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable [Nonempty S] [NeZero n]

variable [NeZero N] {η s h : ℝ}

omit [NeZero N] in
theorem Peak.back (l : Ready M tag b) (v : Legal A b) (hr : r ∈ free A)
    (hu : A' = Function.update A r .live)
    (hm : B M (schedule A') μ = μ) (hp : Peak M tag N s a δ η b A' μ) :
    pinTotal M tag A' N - pinTotal M tag A N ≤ H M.factor μ - s +
      wall a δ n ((free A').card+1) - wall a δ n (free A').card + η := by
  subst A'
  obtain ⟨ν,hν,hj⟩ := backward l.sound ((v.replace r (Row.legal_live l.ge)).allowed l.ge)
    (v.allowed l.ge) hm (by positivity) (extra_live hr) (time_live hr)
  have he := hp A v ν hν
  have hx := mul_le_mul_of_nonneg_left hj (cast_pos n).le
  rw [mul_sub,← mul_assoc (n:ℝ),mul_inv_cancel₀ (cast_pos n).ne',one_mul] at hx
  unfold excess at he
  rw [live_after hr,Nat.cast_succ] at he
  rw [free_after hr (show (Row.live : Row Q k) ≠ .empty by simp)]
  linarith

omit [NeZero N] in
theorem Peak.ahead (l : Ready M tag b) (v : Legal A b) (hz : z ∈ free A)
    (hm : B M (schedule A) μ = μ) (hp : Peak M tag N s a δ η b A μ)
    (hd : ∀ i, Block (D i) b) :
    price μ D + wall a δ n (free A).card - wall a δ n ((free A).card-1) - η ≤
      pinTotal M tag (Function.update A z (.tests D)) N - pinTotal M tag A N := by
  have vt := v.replace z (R := .tests D) hd
  obtain ⟨ν,hν,hj⟩ := forward l.sound (v.allowed l.ge) (vt.allowed l.ge) hm
    (by positivity) (fun i => (hd i).toChan) (extra_test hz D) (time_test hz D)
  have he := hp _ vt ν hν
  have hx := mul_le_mul_of_nonneg_left hj (cast_pos n).le
  rw [mul_add,← mul_assoc (n:ℝ),mul_inv_cancel₀ (cast_pos n).ne',one_mul] at hx
  unfold excess at he
  rw [live_test hz D,eq_sub_iff_add_eq.mpr (free_after hz
    (show (Row.tests D : Row Q k) ≠ .empty by simp))] at he
  linarith

omit [NeZero N] in
theorem Peak.boundary (l : Ready M tag b) (ha : 0 ≤ a) (hδ : 0 < δ)
    (v : Legal A b) (hv : liveSet A ≠ ∅) (hs : δ*n < (free A).card)
    (hm : B M (schedule A) μ = μ) (hp : Peak M tag N s a δ η b A μ)
    (hB : BalancedAt M tag n N b δ η) :
    s ≤ 2*a*(n:ℝ)⁻¹ + 3*η := by
  obtain ⟨T,r,t,hr,hu⟩ := reopen v l.ge hv
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((mul_pos hδ (cast_pos n)).trans hs))
  have hz' := hz
  rw [hu,free_fill _ _ (show (Row.live : Row Q k) ≠ .empty by simp)] at hz'
  have ht := free_after hr (show (Row.live : Row Q k) ≠ .empty by simp)
  rw [← hu] at ht
  obtain ⟨D,hd,hq⟩ := hB T t (by linarith) r hr z (mem_erase.mp hz').2
    (mem_erase.mp hz').1.symm μ
  rw [← hu] at hq
  have h1 := Peak.back l t hr hu hm hp
  have h2 := Peak.ahead l v hz hm hp hd
  have h3 := wall_curve ha δ n (free A).card
  linarith

end
end Sockets


module
public import Sockets.Barrier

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

def excess (M : Model S Q k) (tag : Fin k → Y) (N : ℕ) (s a δ : ℝ)
    (A : Sheet Q k n) (μ : Fin k → Trial Q) :=
  n*J M (schedule A) μ - pinTotal M tag A N - s*(liveSet A).card - wall a δ n (free A).card

def Peak (M : Model S Q k) (tag : Fin k → Y) (N : ℕ) (s a δ η b : ℝ)
    (A : Sheet Q k n) (μ : Fin k → Trial Q) :=
  ∀ (T : Sheet Q k n), Legal T b → ∀ ν, B M (schedule T) ν = ν →
    excess M tag N s a δ T ν ≤ excess M tag N s a δ A μ + η

theorem Ready.excess_bound (l : Ready M tag b) (v : Legal A b)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) (roof k b), phi x ≤ C) (hs : 0 ≤ s)
    (μ : Fin k → Trial Q) :
    excess M tag N s a δ A μ ≤ n*(2*C) - wall a δ n (free A).card := by
  unfold excess
  have hh := mul_le_mul_of_nonneg_left (l.sound.J_le (v.allowed l.ge) μ hc) (cast_pos n).le
  linarith [l.pin_nn v N,mul_nonneg hs (Nat.cast_nonneg (α := ℝ) (liveSet A).card)]

theorem Ready.peak (l : Ready M tag b) (hs : 0 ≤ s) (ha : 0 ≤ a) (he : 0 < η)
    (v : Legal A b) (hm : B M (schedule A) μ = μ)
    (hx : n*s < excess M tag N s a δ A μ) :
    ∃ (T : Sheet Q k n) (ν : Fin k → Trial Q), Legal T b ∧ B M (schedule T) ν = ν ∧
      n*s < excess M tag N s a δ T ν ∧ Peak M tag N s a δ η b T ν := by
  let X := {x : ℝ | ∃ (T : Sheet Q k n) (ν : Fin k → Trial Q), Legal T b ∧ B M (schedule T) ν = ν ∧
    excess M tag N s a δ T ν = x}
  have hw : excess M tag N s a δ A μ ∈ X := ⟨A,μ,v,hm,rfl⟩
  have hb : BddAbove X := by
    obtain ⟨C,_,hc⟩ := phi_cap (roof k b)
    refine ⟨n*(2*C),?_⟩
    rintro _ ⟨T,ν,t,_,rfl⟩
    exact (l.excess_bound t hc hs ν).trans (sub_le_self _ (wall_nn ha δ n _))
  have hz : max (n*s) (sSup X-η) < sSup X :=
    max_lt (hx.trans_le (le_csSup hb hw)) (sub_lt_self _ he)
  obtain ⟨_,⟨T,ν,t,hν,rfl⟩,hr⟩ := exists_lt_of_lt_csSup ⟨_,hw⟩ hz
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hr
  refine ⟨T,ν,t,hν,h1,fun U u ρ hρ => ?_⟩
  exact (le_csSup hb (show excess M tag N s a δ U ρ ∈ X from ⟨_,_,u,hρ,rfl⟩)).trans
    (by linarith)

omit [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero N] [NeZero n] in
theorem free_after (hr : r ∈ free A) {T : Row Q k} (ht : T ≠ .empty) :
    ((free (Function.update A r T)).card:ℝ) + 1 = (free A).card := by
  rw [free_fill _ _ ht]
  exact_mod_cast card_erase_add_one hr

omit [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero N] [NeZero n] in
theorem reopen (v : Legal A b) (hb : 1 ≤ b) (h : liveSet A ≠ ∅) :
    ∃ (T : Sheet Q k n) (r : Fin n), Legal T b ∧ r ∈ free T ∧ A = Function.update T r .live := by
  obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr h
  refine ⟨Function.update A r .empty,r,v.replace r (Row.legal_empty hb),by simp,?_⟩
  rw [Function.update_idem,← mem_live.mp hr,Function.update_eq_self]

end
end Sockets


module

public import MultiView.Schur
public import MultiView.ManyPopulation

@[expose] public section

/-! Convert the determinant condition on every cut to the signal condition. -/

namespace MultiView.Many
open MultiView.Gaussian MultiView.Information Matrix Finset Real Filter
noncomputable section

private theorem subtype_sum {J : Type*} [Fintype J] (p : J → Prop) [DecidablePred p]
    (f : J → ℝ) :
    ∑ i : Subtype p, f i.val = ∑ j, if p j then f j else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) _).symm

private theorem sub_energy {J : Type*} [Fintype J] (C : Matrix J J ℝ)
    (p : J → Prop) [DecidablePred p] :
    frob (C.toBlock (fun j => ¬p j) p) =
      ∑ x, ∑ y, if p x ∧ ¬p y then C y x * C y x else 0 := by
  unfold frob dotProduct
  simp only [toBlock_apply]
  rw [subtype_sum p (fun x => ∑ y : {j // ¬p j}, C y.val x * C y.val x)]
  apply sum_congr rfl
  intro x _
  by_cases hx : p x
  · simpa [hx] using subtype_sum (fun j => ¬p j) (fun y => C y x * C y x)
  · simp [hx]

variable {V D : Type*} [Fintype V] [LinearOrder V] [Fintype D]

private theorem unordered_sum (f : V × V → ℝ) (hz : ∀ a : V, f (a,a) = 0) :
    ∑ z, f z = ∑ p : Edge V, (f p.val + f p.val.swap) := by
  let up (z : V × V) : ℝ := if z.1 < z.2 then f z else 0
  let down' (z : V × V) : ℝ := if z.1 < z.2 then f z.swap else 0
  have he (z : V × V) : f z = up z + down' z.swap := by
    rcases z with ⟨a,b⟩
    rcases lt_trichotomy a b with h|h|h
    · simp [up,down',h,h.not_gt]
    · simp [up,down',h,hz]
    · simp [up,down',h,h.not_gt]
  calc
    _ = ∑ z, (up z + down' z.swap) := sum_congr rfl fun z _ => he z
    _ = (∑ z, up z) + ∑ z, down' z := by
      rw [sum_add_distrib, show ∑ z : V × V, down' z.swap = ∑ z, down' z from
        Equiv.sum_comp (Equiv.prodComm V V) down']
    _ = _ := by
      rw [sum_add_distrib, subtype_sum (fun z : V × V => z.1 < z.2) f,
        subtype_sum (fun z : V × V => z.1 < z.2) (fun z => f z.swap)]

def partCoord (B : Finset V) (z : V × D) : Prop := z.1 ∈ B

instance (B : Finset V) : DecidablePred (partCoord (D := D) B) := by
  unfold partCoord
  infer_instance

def energy (C : Joint V D) (p : Edge V) := frob (pairs C p)

theorem energy_cut (C : Joint V D) (hc : C.PosDef) (B : Finset V) :
    frob (C.toBlock (fun j => ¬partCoord B j) (partCoord B)) = boundary (energy C) B := by
  let pair (a b : V) := C.submatrix (Prod.mk a) (Prod.mk b)
  let f (z : V × V) := if z.1 ∈ B ∧ z.2 ∉ B then frob (pair z.2 z.1) else 0
  have ht (a b : V) : frob (pair b a) = frob (pair a b) := by
    have he : (pair a b)ᵀ = pair b a := by
      ext i j
      simpa [pair] using hc.1.apply (b,i) (a,j)
    rw [← he, frob_transpose]
  rw [sub_energy]
  calc
    _ = ∑ z, f z := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type f]
      apply sum_congr rfl
      intro a _
      simp_rw [Fintype.sum_prod_type (α₁ := V) (α₂ := D)]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      by_cases h : a ∈ B ∧ b ∉ B
      · simp [f,partCoord,h,frob,pair,dotProduct]
      · simp [f,partCoord,h]
    _ = _ := by
      rw [unordered_sum f (by simp [f]), boundary]
      apply sum_congr rfl
      intro p _
      change f p.val + f p.val.swap = if _ then frob (pair p.val.1 p.val.2) else 0
      by_cases h1 : p.val.1 ∈ B <;> by_cases h2 : p.val.2 ∈ B <;>
        simp [f,h1,h2,ht p.val.1 p.val.2]


variable [DecidableEq D]

def cut (C : Joint V D) (B : Finset V) := logCut C (partCoord B)

theorem information_energy (C : Joint V D) (hc : C.PosDef) {h : ℝ} (hs : Small C h)
    (hh : h < 1) (B : Finset V) :
    2*(1-h)^2 * cut C B ≤ boundary (energy C) B := by
  rw [← energy_cut C hc B]
  exact cut_energy hc hs hh (partCoord B)

variable {D' : ℕ → Type*} [∀ n, Fintype (D' n)] [∀ n, DecidableEq (D' n)]
  (C : ∀ n, Joint V (D' n))

/-- The minimum cut requirement written without a possibly empty minimum. -/
def Sufficient (C : ∀ n, Joint V (D' n)) (ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ → (2+ε)*log n ≤ cut (C n) B

theorem cut_signal (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (C n) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (4+ε)*log n ≤ boundary (energy (C n)) B := by
  let h := ε / (4*(2+ε))
  have hp : 0 < h := by unfold h; positivity
  have hh : h < 1 := by
    unfold h
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hfactor : 4+ε ≤ 2*(1-h)^2*(2+ε) := by
    have eq : 4+ε = 2*(1-2*h)*(2+ε) := by unfold h; field_simp; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h]) (by linarith)
  unfold Sufficient at info
  filter_upwards [pop, weak h hp, info, eventually_gt_atTop (1:ℕ)] with n hc hs hi hn
  intro B hb ht
  have hl : 0 ≤ log n := (log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)).le
  refine (mul_le_mul_of_nonneg_right hfactor hl).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hi B hb ht) (by positivity)).trans
    (information_energy (C n) hc hs hh B)

end
end MultiView.Many

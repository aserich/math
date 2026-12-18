module
public import UE.Forward

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

def slack (n k h D : ℕ) (a : ℝ) :=
  k * ((√((1+a)*n)+√((1+a)*n))/h) + h / (D:ℝ)

theorem volume_bound (hu : Flat P n) (hc : Ceiling k c b) (ha : exp (-a) ≤ 1 - c + b)
    (hh : 0 < h) (hk : k ≤ h) (hD : 0 < D) (hm : (m:ℝ) ≤ c*n) (j : ℕ) :
    volume P k m j ≤ sweep D (roof n k c m) j + (n*b + m * slack n k h D (a+c)) := by
  induction m generalizing j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact (volume_roof hu hc j).trans (add_le_add_left (sweep_mono hD (roof_mono n k c _) _) _)
  | succ m ih =>
    rcases le_total (a*n) (j:ℝ) with hj|hj
    · exact (volume_late hu ha hj k (m+1)).trans
        (add_le_add (sweep_mono hD (roof_mono n k c _) _) (le_add_of_nonneg_right
          (by unfold slack; positivity)))
    rw [Nat.cast_succ] at hm
    have hm' : (m:ℝ) ≤ c*n := by linarith
    have hr : (m:ℝ)+j ≤ (1+(a+c))*n := by
      linarith only [hm',hj,Nat.cast_nonneg (α := ℝ) n]
    have hsq := Real.sqrt_le_sqrt hr
    obtain ⟨p,hp,he⟩ := forward P k m j hh
    have hv := lift_le hp hk hh (ih hm' j) (ih hm' (j+h))
    rw [lift_translate] at hv
    have ht := sweep_support (F := roof n k c m) (G := roof n k c (m+1))
      (h := h) hD (roof_dm n k c m) (fun i => roof_far n k c m i hp.1 hh) j
    have hg := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add hsq hsq) (Nat.cast_nonneg (α := ℝ) h))
      (Nat.cast_nonneg (α := ℝ) k)
    rw [Nat.cast_succ]
    unfold slack at hv ⊢
    linarith only [he,hv,ht,hg]

theorem hall_upper (hu : Flat P n) (hc : Ceiling k c b) (ha : exp (-a) ≤ 1-c+b)
    (hh : 0 < h) (hk : k ≤ h) (hD : 0 < D) (hm : (m:ℝ) ≤ c*n) :
    volume P k m 0 ≤ D + (n*b+c*n*slack n k h D (a+c)) :=
  (volume_bound hu hc ha hh hk hD hm 0).trans
    (add_le_add (roof_final hm hD k) (add_le_add_right
      (mul_le_mul_of_nonneg_right hm (by unfold slack; positivity)) _))

end
end UE


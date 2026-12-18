module
public import UE.ParityCost
public import UE.ParityCharacter

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Parity
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


variable [Nonempty V]

/-- Only use new rows supported in S. Recentring the sign on a common
constant absorbs both the odd and the even arity cases. -/
theorem signed_row (hp : 0 ≤ p) {S : Finset V} (hs : (p+2*ε)*Fintype.card V ≤ (S.card:ℝ))
    {v : V → Bit} (hv : closeTo (checks k) ε S v) :
    p^k ≤ (iid (uniformLaw V) k).E (fun e => inside e S * sign (value e v)) := by
  obtain ⟨b,hb,hv⟩ := hv
  simp_rw [← restricted_product S _ v hb]
  rw [iid_mult,restricted_average]
  exact pow_le_pow_left₀ hp ((le_div_iff₀ (by positivity)).mpr (by linarith only [hs,hv])) k

theorem redundancy_bound {x : Table V m k} (hp : 0 ≤ p) {S : Finset V}
    (hs : (p+2*ε)*Fintype.card V ≤ (S.card:ℝ))
    (h : ∀ v, kernel x v → closeTo (checks k) ε S v) :
    p^k ≤ chance (iid (uniformLaw V) k) (redundant x) := by
  let R := iid (uniformLaw V) k
  let F (e : Row V k) (v) := mask (kernel x v) * (inside e S * sign (value e v))
  have hl (v) : mask (kernel x v) * p^k ≤ R.E (fun e => F e v) := by
    unfold F
    rw [R.left]
    by_cases hv : kernel x v
    · exact mul_le_mul_of_nonneg_left (signed_row hp hs (h v hv)) (mask_nn _)
    rw [drop hv,zero_mul,zero_mul]
  have hu (e : Row V k) : ∑ v, F e v ≤ count x * mask (redundant x e) := by
    rw [← character_identity]
    have hF : ∑ v, F e v = inside e S * character x e := by
      unfold character F
      rw [mul_sum]
      exact sum_congr rfl fun v _ => mul_left_comm .. 
    rw [hF,character_identity]
    exact mul_le_of_le_one_left (mul_nonneg (count_pos x).le (mask_nn _)) ((inside_gain _).bounds _).2
  apply le_of_mul_le_mul_left _ (count_pos x)
  have hv := sum_le_sum (s := univ) (fun v _ => hl v)
  rw [← sum_mul,← R.sum] at hv
  have hw := R.mono hu
  rw [R.left] at hw
  exact hv.trans hw

def wide (p ε : ℝ) (x : Table V m k) :=
  ∃ S : Finset V, p * Fintype.card V ≤ (S.card:ℝ) ∧
   ∀ v, kernel x v → closeTo (checks k) ε S v

theorem wide_growth (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k : ℕ)
    (hp : 0 ≤ p) (ε : ℝ) :
    RowGrowth V k (fun _ x => cost x) (fun _ x => wide (p+2*ε) ε x) (p^k) := by
  refine ⟨fun _ x => cost_lower x,?_,?_⟩
  · intro m x hx e
    obtain ⟨S,hS,h⟩ := hx
    exact ⟨S,hS,fun v hv => h v ((cons_iff _ _ _).mp hv).1⟩
  intro m x
  simp only [cost_step,Dist.add,Dist.const]
  refine add_le_add le_rfl ?_
  by_cases hx : wide (p+2*ε) ε x
  · rw [keep hx,mul_one]
    obtain ⟨S,hS,h⟩ := hx
    exact redundancy_bound hp hS h
  rw [drop hx,mul_zero]
  exact chance_nn _ _

theorem wide_rare {M : ℕ → ℕ} (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate M (density k y)) (hp : survival y < p) (ε : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → chance (draw V k (M n)) (wide (p+2*ε) ε) ≤ δ := by
  have h0 := (surv (hz.trans hy)).1
  have h1 := pow_lt_pow_left₀ hp h0.le (by omega : k ≠ 0)
  filter_upwards [witness_bound (k := k) (G := fun _ _ _ _ _ x => cost x)
    (upper_cost hk) hk hz he hy hm h1 hd] with n hn
  intro V _ _ _ hv
  exact hn hv (fun _ x => wide (p+2*ε) ε x) (wide_growth V k (h0.trans hp).le ε)

end Parity
end
end UE

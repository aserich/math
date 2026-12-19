module
public import ModuleSAT.Tangent

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

def rates (w : Marks G F k) (t : ℝ) (x : Rate G) (μ : Law G) : Rate G :=
  x + t • inbox w μ

def update (w : Marks G F k) (t : ℝ) (x : Rate G) (μ : Law G) :=
  site (rates w t x μ)

def score (w : Marks G F k) (t : ℝ) (x : Rate G) (μ : Law G) :=
  (update w t x μ).E hsize + t * (charge (inbox w μ) (bill μ) - gain w μ)

def best (w : Marks G F k) (t : ℝ) (x : Rate G) : ℝ :=
  sSup (score w t x '' {μ | update w t x μ = μ})

theorem rates_nn (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x) (μ : Law G) :
    0 ≤ rates w t x μ :=
  add_nonneg hx (smul_nonneg ht (inbox_nn w μ))

theorem rates_order (w : Marks G F k) (ht : 0 ≤ t) (x : Rate G) (h : Below μ ν) :
    Freer (rates w t x μ) (rates w t x ν) := by
  intro f hf _
  rw [rates,rates,charge_left,charge_left,charge_scale,charge_scale]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ht
  rw [inbox_charge,inbox_charge]
  exact w.mono fun a => (h.product k).anti fun _ _ he =>
    sum_le_sum fun i _ => hf (msg_mono a he i)

theorem update_order (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x) (h : Below μ ν) :
    Below (update w t x μ) (update w t x ν) :=
  (rates_order w ht x h).site_le (rates_nn w ht hx μ) (rates_nn w ht hx ν)

theorem update_ct (w : Marks G F k) (t : ℝ) (x : Rate G) :
    Continuous (update w t x) :=
  site_ct.comp (continuous_const.add ((inbox_ct w).const_smul t))

theorem score_ct (w : Marks G F k) (t : ℝ) (x : Rate G) :
    Continuous (score w t x) :=
  ((Dist.E_ct hsize).comp (update_ct w t x)).add
    (continuous_const.mul ((charge_ct (inbox_ct w) bill_ct).sub (gain_ct w)))

theorem ordered_step (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hu : update w t x μ = ν) (h : Below μ ν ∨ Below ν μ) :
    score w t x μ ≤ score w t x ν := by
  have he := site_support (rates_nn w ht hx μ) (rates_nn w ht hx ν)
    (h.imp (rates_order w ht x) (rates_order w ht x))
  rw [charge_diff,rates,rates,charge_left,charge_left,charge_scale,charge_scale] at he
  change -( _ - _ ) ≤ (update w t x ν).E hsize - (update w t x μ).E hsize at he
  rw [show site (x + t • inbox w μ) = ν from hu] at he
  have hf := gain_support w h
  rw [charge_sub] at hf
  unfold score
  linarith [mul_le_mul_of_nonneg_left hf ht]

theorem closed_below {X : Type} [TopologicalSpace X] {f g : X → Law G}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {u | Below (f u) (g u)} := by
  unfold Below
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun c => ?_
  simp only [Set.ofPred_forall (fun (_ : Monotone c) (u : X) => (f u).E c ≤ (g u).E c)]
  exact isClosed_iInter fun _ =>
    isClosed_le ((Dist.E_ct _).comp hf) ((Dist.E_ct _).comp hg)

end
end ModuleSAT


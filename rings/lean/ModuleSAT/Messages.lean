module
public import ModuleSAT.Reach
public import ModuleSAT.Weave

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

/-- Expected logarithmic index for a unary restriction. -/
def bill (μ : Law G) : Rate G := fun C => μ.E fun U => cost U C

def charge (x f : Rate G) : ℝ := ∑ C, x C * f C

def gain (w : Marks G F k) (μ : Law G) :=
  w.E fun a => (iid μ k).E fun U => hsize (reach a U)

/-- Intensity of the k incoming restrictions per row. -/
def inbox (w : Marks G F k) (μ : Law G) : Rate G :=
  fun C => w.E fun a => (iid μ k).E fun U => ∑ i, mask (msg a U i = C)

theorem charge_left (x y f : Rate G) :
    charge (x+y) f = charge x f + charge y f := by simp [charge,add_mul,sum_add_distrib]

theorem charge_diff (x y f : Rate G) :
    charge (x-y) f = charge x f - charge y f := by simp [charge,sub_mul,sum_sub_distrib]

theorem charge_scale (t : ℝ) (x f : Rate G) :
    charge (t • x) f = t * charge x f := by simp [charge,Finset.mul_sum,mul_assoc]

theorem charge_sub (x f g : Rate G) :
    charge x (f-g) = charge x f - charge x g := by simp [charge,mul_sub,sum_sub_distrib]

theorem charge_mono (hx : 0 ≤ x) {f g : Rate G} (h : f ≤ g) :
    charge x f ≤ charge x g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx i)

theorem charge_E {X : Type} [Fintype X] (p : Dist X) (x : Rate G) (f : X → Rate G) :
    charge x (fun C => p.E fun u => f u C) = p.E fun u => charge x (f u) := by
  simp only [charge,Dist.sum,Dist.left]

theorem bill_nn (μ : Law G) : 0 ≤ bill μ :=
  fun _ => μ.nonneg fun _ => cost_nonneg _ _

theorem bill_le (μ : Law G) (C : AddSubgroup G) : bill μ C ≤ log (Nat.card G) :=
  (μ.mono (fun U => cost_le U C)).trans_eq (μ.const _)

theorem bill_mono (h : Below μ ν) : bill μ ≤ bill ν :=
  fun C => h _ fun _ _ he => cost_mono he C

@[simp] theorem bill_bot (μ : Law G) : bill μ ⊥ = μ.E hsize := by simp [bill]

theorem gain_nn (w : Marks G F k) (μ : Law G) : 0 ≤ gain w μ :=
  w.nonneg fun _ => Dist.nonneg _ fun _ => hsize_nonneg _

theorem gain_le (w : Marks G F k) (μ : Law G) : gain w μ ≤ log (Nat.card F) := by
  rw [← hsize_top]
  exact (w.mono fun _ => (Dist.mono _ fun _ => hsize_mono le_top).trans_eq
    (Dist.const _ _)).trans_eq (w.const _)

theorem gain_mono (w : Marks G F k) (h : Below μ ν) : gain w μ ≤ gain w ν :=
  w.mono fun a => h.product k _ fun _ _ he => hsize_mono (reach_mono a he)

theorem inbox_nn (w : Marks G F k) (μ : Law G) : 0 ≤ inbox w μ :=
  fun _ => w.nonneg fun _ => Dist.nonneg _ fun _ => sum_nonneg fun _ _ => mask_nn _

theorem inbox_charge (w : Marks G F k) (μ : Law G) (f : Rate G) :
    charge (inbox w μ) f =
      w.E fun a => (iid μ k).E fun U => ∑ i, f (msg a U i) := by
  classical
  unfold charge inbox
  simp only [← Dist.right]
  rw [← w.sum univ (fun a C => (iid μ k).E fun U => (∑ i, mask (msg a U i = C)) * f C)]
  apply Dist.eq
  intro a
  rw [← Dist.sum _ univ (fun U C => (∑ i, mask (msg a U i = C)) * f C)]
  apply Dist.eq
  intro U
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mask,ite_mul]

theorem inbox_mono (w : Marks G F k) (h : Below μ ν) {f : Rate G} (hf : Monotone f) :
    charge (inbox w μ) f ≤ charge (inbox w ν) f := by
  rw [inbox_charge,inbox_charge]
  exact w.mono fun a => h.product k _ fun _ _ he =>
    sum_le_sum fun i _ => hf (msg_mono a he i)

theorem inbox_mass (w : Marks G F k) (μ : Law G) : ∑ C, inbox w μ C = k := by
  simpa [charge] using inbox_charge w μ (fun _ => 1)

theorem bill_ct : Continuous (bill (G := G)) :=
  continuous_pi fun _ => Dist.E_ct _

theorem gain_ct (w : Marks G F k) : Continuous (gain w) :=
  Dist.exp_ct continuous_const fun _ => (Dist.E_ct _).comp (iid_ct k)

theorem inbox_ct (w : Marks G F k) : Continuous (inbox w) :=
  continuous_pi fun _ => Dist.exp_ct continuous_const fun _ => (Dist.E_ct _).comp (iid_ct k)

theorem charge_ct {I : Type} [TopologicalSpace I] {x f : I → Rate G}
    (hx : Continuous x) (hf : Continuous f) : Continuous fun i => charge (x i) (f i) :=
  continuous_finsetSum _ fun C _ =>
    ((continuous_apply C).comp hx).mul ((continuous_apply C).comp hf)

end
end ModuleSAT


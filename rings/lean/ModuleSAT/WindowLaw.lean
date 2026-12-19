module
public import ModuleSAT.Intensity

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}
  {M N : ℕ → ℕ} {u' v' : ℕ → ℝ} {c : ℝ}

theorem Vanishes.transfer {d : ℕ → ℝ} (h : Vanishes d)
    (hv : Tendsto v' atTop (𝓝 t)) (he : ∀ᶠ n in atTop, |u' n - v' n| ≤ d n) :
    Tendsto u' atTop (𝓝 t) := by
  have hh : Tendsto (fun n => u' n - v' n) atTop (𝓝 0) := h.bound he
  simpa only [sub_add_cancel,zero_add] using hh.add hv

theorem Window.cycles (hc : Window M l c) (hl : 1 ≤ l)
    (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) (j : ℕ) :
    Vanishes (fun n => chance (systemLaw w q (n+1) (M n))
      (crowded (j+1) ((k-1)*(j+1)))) := by
  have hh := (hc.sparse hl).next.pow (j+1)
  rw [zero_pow (by omega)] at hh
  have hv : Vanishes (fun n => ((M n:ℝ)/(n+1:ℝ))^(j+1)) := hh
  refine (hv.right ((((k-1)*(j+1):ℕ):ℝ)^(k*(j+1)))).bound ?_
  filter_upwards [eventually_ge_atTop ((k-1)*(j+1))] with n hn
  rw [abs_of_nonneg (chance_nn _ _),← Nat.cast_succ]
  exact cycle_bound _ _ _ _ hk (by omega)

theorem Window.exceptions (hc : Window M l c) (hl : 1 ≤ l)
    (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) :
    Vanishes (fun n => chance (systemLaw w q (n+1) (M n)) (extraneous l)) := by
  have hh : Vanishes (fun n => (M n:ℝ)/(n+1:ℝ)) := (hc.sparse hl).next
  have hu : Vanishes (fun n => ∑ j ∈ range l,
      chance (systemLaw w q (n+1) (M n)) (crowded (j+1) ((k-1)*(j+1)))) := by
    simpa only [Vanishes,sum_const_zero] using
      (tendsto_finsetSum (a := fun _ => (0:ℝ)) (range l) (fun j _ => hc.cycles hl w q hk j))
  refine (hu.add ((hh.mul (hc.powers hl)).right
    ((treeSize k (l+1):ℝ)^(k*(l+1))))).bound ?_
  filter_upwards [eventually_ge_atTop (treeSize k (l+1))] with n hn
  rw [abs_of_nonneg (chance_nn _ _)]
  unfold extraneous
  refine (chance_pair _ _ _).trans (add_le_add (chance_boole _ _ _ (fun _ h => h)) ?_)
  rw [← Nat.cast_succ]
  exact large_bound _ _ _ _ hl hk (by omega)

theorem Window.void (hc : Window M l c) (hl : 2 ≤ l)
    (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) :
    Tendsto (fun n => voidProb w q (n+1) (family (M n) l)) atTop
      (𝓝 (exp (-(c^l/l.factorial * intensity w q l)))) := by
  have hh := hc.mean hl w q hk
  have ht := ((hc.rate hl w q hk).add (hit_small w q hk hl)).mul hh
  refine ht.transfer ((Real.continuous_exp.tendsto _).comp hh.neg) ?_
  refine Eventually.of_forall fun n => ?_
  have hu := void_estimate (n := n+1) w q (Subset.refl (family (M n) l))
  rw [family_count,mul_comm (↑((M n).choose l) * hitRate w q (n+1) l)] at hu
  exact hu

theorem First.iid_limit (h : First p q k l) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hc : Window M l c) :
    Tendsto (fun n => success (iid p k) q (n+1) (M n)) atTop
      (𝓝 (exp (-(c^l/l.factorial * intensity (iid p k) q l)))) :=
  (hc.exceptions (by omega) _ _ (by omega)).transfer
    (hc.void hl _ _ (by omega)) (Eventually.of_forall fun _ => h.error hk _)

end
end ModuleSAT


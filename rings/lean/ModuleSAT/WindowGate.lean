module
public import ModuleSAT.WindowLaw
public import ModuleSAT.Shifted

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}
  {M N : ℕ → ℕ} {u' v' : ℕ → ℝ} {c : ℝ}

theorem given_gap {X : Type} [Fintype X] (p : Dist X) (H : X → Prop)
    (f : X → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1) :
    |(given p H).E f - p.E f| ≤ 1 - chance p H := by
  by_cases hh : 0 < chance p H
  · have hl := given_le hh hf
    have hu' := given_le (f := fun i => 1 - f i) hh (fun i => sub_nonneg.mpr (hu i))
    simp only [Dist.sub,Dist.const] at hu'
    have h0 := (given p H).nonneg hf
    have h1 := ((given p H).mono hu).trans_eq ((given p H).const _)
    have hc := chance_le p H
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  rw [given,dite_eq_right hh,sub_self,abs_zero]
  exact sub_nonneg.mpr (chance_le _ _)

theorem sparse_transfer (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) (hc : Density M 0)
    (hh : Tendsto (fun n => success (iid p k) q (n+1) (M n)) atTop (𝓝 t)) :
    Tendsto (fun n => satProb p q k (n+1) (M n)) atTop (𝓝 t) := by
  let w := iid p k
  have he : Tendsto (fun n => chance (draws w (n+1) (M n)) simpleRows) atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb =>
      Eventually.of_forall fun _ => lt_of_le_of_lt (chance_le _ _) hb⟩
    exact (gate_limit w hc (b := b) (by simpa using hb)).mono (fun _ h => h.2)
  have hv : Vanishes (fun n => 1 - chance (draws w (n+1) (M n)) simpleRows) := by
    simpa [Vanishes] using he.const_sub 1
  refine hv.transfer hh ?_
  filter_upwards [gate_limit w hc (b := 0) (Real.exp_pos _)] with n hn
  rw [satProb,success_eq,simple_gate w _ hn.1]
  exact given_gap _ _ _ (fun _ => chance_nn _ _) (fun _ => chance_le _ _)

theorem First.window (h : First p q k l) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hc : Window M l c) :
    Tendsto (fun n => satProb p q k (n+1) (M n)) atTop
      (𝓝 (exp (-(c^l/l.factorial * intensity (iid p k) q l)))) :=
  sparse_transfer _ _ _ (hc.sparse (by omega)) (h.iid_limit hk hl hc)

theorem First.single (h : First p q k 1) (hk : 2 ≤ k) (m : ℕ) :
    Tendsto (fun n => satProb p q k (n+1) m) atTop
      (𝓝 ((1 - intensity (iid p k) q 1)^m)) := by
  have hw : Window (fun _ => m) 1 m := by simp [Window,treeScale]
  refine sparse_transfer _ _ k (hw.sparse (le_refl _)) ?_
  have he : Tendsto (fun n => voidProb (iid p k) q (n+1) (family m 1)) atTop
      (𝓝 ((1 - intensity (iid p k) q 1)^m)) := by
    have hh := ((single_hit (iid p k) q (by omega)).const_sub 1).pow m
    exact hh.congr' (Eventually.of_forall fun n => by
      simp [singles _ _ (Subset.refl (family m 1))])
  exact (hw.exceptions (le_refl _) (iid p k) q (by omega)).transfer he
    (Eventually.of_forall fun _ => h.error hk _)

end
end ModuleSAT


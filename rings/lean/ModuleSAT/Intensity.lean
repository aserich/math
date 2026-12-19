module
public import ModuleSAT.Binomial

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}
  {M N : ℕ → ℕ} {u' v' : ℕ → ℝ} {c : ℝ}

def intensity (w : Marks G F k) (q : Dist F) (l : ℕ) :=
  templateMass w q l / (treeSize k l).factorial

theorem First.intensity_pos (h : First p q k l) (hk : 2 ≤ k) :
    0 < intensity (iid p k) q l :=
  div_pos (h.mass hk) (by exact_mod_cast Nat.factorial_pos _)

theorem scaled_hit (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Tendsto (fun n => treeScale l n ^ l * hitRate w q (n+1) l) atTop
      (𝓝 (intensity w q l)) := by
  have hh := (standard_binomial (treeSize k l)).mul_const (templateMass w q l)
  rw [one_div,inv_mul_eq_div] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [hit_rate,Nat.cast_succ,scale_eq hl]
  have hv : k*l = treeSize k l + (l-1) := by
    have := powers_cover hk l
    unfold treeSize
    omega
  rw [hv,pow_add (n+1:ℝ)]
  field_simp

theorem single_hit (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) :
    Tendsto (fun n => hitRate w q (n+1) 1) atTop (𝓝 (intensity w q 1)) := by
  simpa [treeScale] using scaled_hit w q hk (l := 1) (le_refl _)

theorem hit_small (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) (hl : 2 ≤ l) :
    Vanishes (fun n => hitRate w q (n+1) l) := by
  have he := (scaled_hit w q hk (l := l) (by omega)).div_atTop
    ((tendsto_pow_atTop (n := l) (by omega)).comp (scale_grows hl))
  exact he.congr' (Eventually.of_forall fun n => by
    have hs := scale_pos l n
    simp only [Function.comp_apply]
    field_simp)

theorem Window.mean (hc : Window M l c) (hl : 2 ≤ l)
    (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) :
    Tendsto (fun n => ((M n).choose l:ℝ) * hitRate w q (n+1) l) atTop
      (𝓝 (c^l / l.factorial * intensity w q l)) := by
  have he := (hc.binomial hl l).mul (scaled_hit w q hk (l := l) (by omega))
  exact he.congr' (Eventually.of_forall fun n => by
    have hs := scale_pos l n
    field_simp)

theorem Window.overlap (hc : Window M l c) (hl : 2 ≤ l)
    (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) :
    Vanishes (fun n => ((M n).choose (l-1):ℝ) * hitRate w q (n+1) l) := by
  have he := ((hc.binomial hl (l-1)).mul (scaled_hit w q hk (l := l) (by omega))).div_atTop
    (scale_grows hl)
  exact he.congr' (Eventually.of_forall fun n => by
    rw [show treeScale l n ^ l = treeScale l n ^ (l-1)*treeScale l n by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    have hs := scale_pos l n
    field_simp)

theorem Window.rate (hc : Window M l c) (hl : 2 ≤ l)
    (w : Marks G F k) (q : Dist F) (hk : 1 ≤ k) :
    Vanishes (fun n => errorRate k l (M n) (n+1) (hitRate w q (n+1) l)) := by
  have hh : Vanishes (fun n => (M n:ℝ)/(n+1:ℝ)) := (hc.sparse (by omega)).next
  refine (((hh.right k).right (treeSize k l)).add ((hc.overlap hl w q hk).left l)).congr ?_
  exact Eventually.of_forall fun n => by unfold errorRate;rw [Nat.cast_succ];ring

end
end ModuleSAT


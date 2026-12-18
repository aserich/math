module
public import Optimizers.Permutations

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [Nonempty Q] {θ : ℝ}

theorem coordinate [DecidableEq Q] {M : AddSubmonoid (Q → ℝ)}
    (hc : Constants M) (h : Rays M v) (hz : ∑ i, v i = 0)
    (hu : ∃ j, v j ≠ 0) (i : Q) (y : ℝ) :
    (fun z => if z = i then y else 0) ∈ M := by
  obtain ⟨j,hj⟩ := hu
  let e := Equiv.swap i j
  let w := fun z => v (e z)
  have he : w i ≠ 0 := by simpa [w,e] using hj
  have hw : ∑ z, w z = 0 := (Equiv.sum_comp e v).trans hz
  let q := (Fintype.card Q:ℝ)
  let c := -y / (q * w i)
  have hq : q ≠ 0 := by unfold q; positivity
  have heq : -c * q * w i = y := by unfold c; field_simp
  have hm : (∑ j, fun z => c * w (Equiv.swap i j z)) ∈ M :=
    M.sum_mem (fun j _ => signed hc h (e * Equiv.swap i j) c)
  have hd := M.add_mem (M.add_mem hm (signed hc h e (-c * (q-1)))) (hc (-(c*w i)))
  convert hd using 1
  funext z
  rw [Pi.add_apply,Pi.add_apply,Finset.sum_apply]
  rw [← heq]
  exact (swap_sum w hw i z c).symm

theorem span_all {M : AddSubmonoid (Q → ℝ)} (hc : Constants M) (h : Rays M v)
    (hz : ∑ i, v i = 0) (hu : ∃ j, v j ≠ 0) (y : Q → ℝ) : y ∈ M := by
  classical
  convert M.sum_mem (t:=univ) (fun i _ => coordinate hc h hz hu i (y i)) using 1
  funext z
  rw [Finset.sum_apply,Fintype.sum_ite_eq]

end
end Selection.Optimizers

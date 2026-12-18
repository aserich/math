module
public import Profiles.Reports
public import Sockets.Separate

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}

variable [Fintype I] [Fintype J] [Fintype Q]

theorem prod_image (e : I ↪ J) {g : J → ℝ} (h : ∀ j ∉ Set.range e, g j = 1) :
    (∏ j, g j) = ∏ i, g (e i) := by
  rw [← prod_map]
  exact (prod_subset (subset_univ _) fun j _ hj =>
    h j fun ⟨i,hi⟩ => hj (mem_map.mpr ⟨i,mem_univ _,hi⟩)).symm

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
theorem sample_product (u : J → Selection.Dist Q) (e : I ↪ J) (v : I → Q → ℝ) :
    (joint u).E (fun z => ∏ i, v i (z (e i))) = ∏ i, (u (e i)).E (v i) := by
  let w := Function.extend e v (fun _ _ => (1:ℝ))
  have hw (i) : w (e i) = v i := e.injective.extend_apply _ _ _
  have wo (j) (h : j ∉ Set.range e) : w j = fun _ => (1:ℝ) :=
    Function.extend_apply' _ _ _ h
  have he (z : J → Q) : (∏ j, w j (z j)) = ∏ i, v i (z (e i)) := by
    rw [prod_image e (g := fun j => w j (z j)) (fun j h => by rw [wo j h])]
    simp only [hw]
  simp_rw [← he]
  rw [joint_E_prod,prod_image e (g := fun j => (u j).E (w j))
    (fun j h => by rw [wo _ h,Selection.Dist.const])]
  simp only [hw]

theorem sample (u : J → Selection.Dist Q) (e : I ↪ J) :
    (joint u).image (fun z => z ∘ e) = joint (u ∘ e) := by
  classical
  apply Selection.Dist.ext
  intro z
  have he := sample_product u e (fun i a => if a = z i then 1 else 0)
  rw [Selection.Dist.image_indicator]
  simpa [prod_boole,Selection.Dist.E,mul_ite,funext_iff,Function.comp_def,joint_apply] using he

theorem read_part (u : J → Selection.Dist Q) (e : I ↪ J)
    (C : Report (I → Q)) (q : Quantity) :
    q.pay (joint u) (Report.read (fun z => z ∘ e) C) = q.pay (joint (u ∘ e)) C := by
  rw [q.pullback,sample]

end
end Profiles


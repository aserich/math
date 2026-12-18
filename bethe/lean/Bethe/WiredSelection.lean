module
public import Bethe.WiredRule

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W}
variable {r i j k : ℕ} {u z : ℕ → ℕ → ℝ} {s t δ : ℝ}

variable {L M : Law c W} {X Y : Assign c W}

theorem agrees_wired (hc : 0 < c) (h₁ : c ≤ 1) (ht : 0 < t)
    (h : solutionAt t (X.put a,r)) (hi : a.Reach r i) :
    X.val a i = a.atWired t i := by
  obtain ⟨hp,hu⟩ := h.fields
  have he : a.Equation r t (X.put a).u := hp
  have hn : a.Positive r (X.put a).u := hu
  obtain ⟨hm,hk⟩ := highest_solves hc ht.le a r
  have hh := pointwise_unique hc h₁ ht he hm hn hk
  refine (h i hi).1.trans (congrArg (spin c) ?_)
  change a.b i + (∑ j ∈ a.near i, g c (a.w i j) ((X.put a).u j i)) + t = a.wireTotal t i
  rw [add_right_comm,wireTotal]
  exact congrArg (_+·) (sum_congr rfl fun j hj => congrArg (g c (a.w i j))
    (hh j (Relation.ReflTransGen.tail hi hj) i (a.sym i j hj)))

theorem Law.same_assignment (L : Law c W) (hc : 0 < c) (t : ℝ)
    (h : ∀ᵐ r ∂L.μ, ∀ i, r.1.Reach r.2 i → X.val r.1 i = Y.val r.1 i) :
    (X.applyLaw hc L).tilted t = (Y.applyLaw hc L).tilted t := by
  let f (r : Root c W) := site c (r.1.b r.2+t) (r.1.x r.2)
  have hf : Measurable f := meas_select (f:=fun (r : Root c W) i => f (r.1,i))
    (fun i => (meas_site c ((mb i).add measurable_const) (mx i)).comp measurable_fst) measurable_snd
  have hg : Measurable (fun r : Root c W => ENNReal.ofReal (-(bonds r/2))) :=
    ((mbonds (W:=W) hc).div_const 2).neg.ennreal_ofReal
  change Tree.extendedPair (L.μ.map X.decorate) f bonds =
    Tree.extendedPair (L.μ.map Y.decorate) f bonds
  rw [Tree.extendedPair,Tree.extendedPair,Tree.edgeLoss,Tree.edgeLoss,
    integral_map (X.mdecorate hc).aemeasurable hf.aestronglyMeasurable,
    integral_map (Y.mdecorate hc).aemeasurable hf.aestronglyMeasurable,
    lintegral_map hg (X.mdecorate hc),lintegral_map hg (Y.mdecorate hc)]
  refine congrArg₂ (fun (u : ℝ) (s : ℝ≥0∞) => (u:EReal) - s) (integral_congr_ae ?_)
    (lintegral_congr_ae ?_)
  · filter_upwards [h] with r hr
    exact congrArg (site c (r.1.b r.2+t)) (hr _ Relation.ReflTransGen.refl)
  filter_upwards [h] with r hr
  refine congrArg (fun y : ℝ => ENNReal.ofReal (-(y/2))) (show bonds (X.decorate r) =
    bonds (Y.decorate r) from sum_congr rfl fun j hj => ?_)
  exact congrArg₂ (K c (r.1.w r.2 j)) (hr _ Relation.ReflTransGen.refl)
    (hr _ (Relation.ReflTransGen.tail Relation.ReflTransGen.refl hj))

theorem Law.wired_positive (L : Law c W) (hc : 0 < c) (h₁ : c ≤ 1) (ht : 0 < t) :
    ((wireRule W hc ht.le).applyLaw hc L).tilted t = (L.curve t : EReal) := by
  obtain ⟨X,_,hp,he⟩ := L.attained_shift hc ht.le
  have hh : ∀ᵐ r ∂L.μ, solutionAt t (X.put r.1,r.2) :=
    (ae_map_iff (X.mdecorate hc).aemeasurable msolutionAt).mp hp
  refine Eq.trans (L.same_assignment (Y:=X) hc t ?_) he
  filter_upwards [hh] with r h i hi
  exact (agrees_wired hc h₁ ht h hi).symm

theorem Law.wired_approx (L : Law c W) (hc : 0 < c) (h₁ : c ≤ 1) (n : ℕ) :
    ∃ x : L.tree.V → ℝ, (L.tree.perturbed n).Wins c x ∧
    ∀ᵐ r ∂L.μ, ∀ i, r.1.Reach r.2 i → ∀ z, x (r.1.seen z i) = r.1.atWired (Tree.bias n) i := by
  have ht := Tree.bias_pos n
  obtain ⟨F,hF⟩ := Tree.deterministic hc (L.tree.field_bounded L.bounded ht.le)
  let H := fun k => (F k).shift ht.le
  have hx := (hF _ (.refl _) (L.tree.field_bounded L.bounded ht.le)).1
  have hh := L.assigned_shift hc ht.le (L.chosen H)
    (hx.bp hc (L.tree.field_bounded L.bounded ht.le))
  have hs : ∀ᵐ r ∂L.μ, solutionAt (Tree.bias n) ((L.choose H).put r.1,r.2) :=
    (ae_map_iff ((L.choose H).mdecorate hc).aemeasurable msolutionAt).mp hh
  refine ⟨Tree.Rule.limit H L.tree,hx.1,?_⟩
  filter_upwards [hs] with r hr i hi z
  exact (L.chosen H _ _ _).trans (agrees_wired hc h₁ ht hr hi)

theorem Law.at_zero (L : Law c W) (hc : 0 < c) (h₁ : c ≤ 1) {x : L.tree.V → ℝ}
    (hx : L.tree.Greatest c x) :
    ∀ᵐ r ∂L.μ, ∃ z, ∀ i, r.1.Reach r.2 i → x (r.1.seen z i) = r.1.atWired 0 i := by
  choose Y hY hm using L.wired_approx hc h₁
  have ht : Tendsto Tree.bias atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Tree.bias_lim,Eventually.of_forall fun n => (Tree.bias_pos n).le⟩
  filter_upwards [L.reach_ae (hx.perturbation hc L.bounded hY),ae_all_iff.mpr hm] with r hr hh
  obtain ⟨z,hz⟩ := hr
  refine ⟨z,fun i hi => ?_⟩
  have he := (atWired_limit hc le_rfl r.1 i).comp ht
  exact tendsto_nhds_unique (hz _ hi) (he.congr' (Eventually.of_forall fun n => (hh n _ hi z).symm))

theorem Law.tilted_zero (L : Law c W) : L.tilted 0 = L.objective := by
  simp only [tilted,add_zero,objective]
  rfl

theorem Law.wired_value (L : Law c W) (hc : 0 < c) (h₁ : c ≤ 1) :
    ((wireRule W hc (t:=0) le_rfl).applyLaw hc L).objective = L.bethe := by
  obtain ⟨F,hF⟩ := Tree.deterministic hc L.bounded
  have hx := (hF _ (.refl _) L.bounded).1
  have hw := L.at_zero hc h₁ hx
  rw [← tilted_zero,L.same_assignment (Y:=L.choose F) hc 0 ?_,tilted_zero,
    L.change_objective hc _ hx.1.1 (L.chosen F),L.bethe_eq hc]
  · exact (hx.1.1.extended_max hc L.bounded).mpr hx.1
  filter_upwards [hw] with r hr i hi
  obtain ⟨z,hz⟩ := hr
  exact (hz i hi).symm.trans (L.chosen F _ z _)

end
end Bethe.Net

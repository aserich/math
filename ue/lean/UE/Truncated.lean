module
public import UE.Pair

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

omit [DecidableEq A] in
theorem risk_parts (W : Rules A M k) (t : ℝ) (G : Table V m k → Prop) (X : Sample V M m k) :
    mask (G X.1) * risk W X ≤ 1 - 2*paid W G X +
      sliceCount W.pair (fun y => skew y ≤ radius (Fintype.card V)) X +
      2 * sliceCount W.pair (fun y => radius (Fintype.card V) < skew y ∧ skew y ≤ t) X +
      2 * (mask (G X.1) * sliceCount W.pair (fun y => t < skew y) X) := by
  let r := radius (Fintype.card V)
  let F (z : V → A × A) := skew z ≤ r
  let H (z : V → A × A) := r < skew z
  let L (z : V → A × A) := r < skew z ∧ skew z ≤ t
  let U (z : V → A × A) := t < skew z
  have hh := slice_union W.pair X (fun _ => True) F H fun z _ => le_or_gt _ _
  rw [slice_true,normalized_pair] at hh
  have he := slice_union W.pair X H L U fun z h =>
    (le_or_gt (skew z) t).imp_left fun a => ⟨h,a⟩
  have hc := slice_nn W.pair F X
  have hl := slice_nn W.pair L X
  change mask (G X.1)*((normalized W X - 1)^2 + sliceCount W.pair H X) ≤
    1-2*(mask (G X.1)*normalized W X)+sliceCount W.pair F X+2*sliceCount W.pair L X+
    2*(mask (G X.1)*sliceCount W.pair U X)
  by_cases hg : G X.1
  · rw [keep hg]
    linarith only [hh,he]
  rw [drop hg]
  linarith only [hc,hl]

omit [DecidableEq A] in
theorem risk_estimate (W : Rules A M k) (G : Table V m k → Prop)
    (h1 : 1-3*ε ≤ (game W V m).E (paid W G))
    (h2 : (game W V m).E (sliceCount W.pair (fun y => skew y ≤ radius (Fintype.card V))) ≤ 1+ε)
    (h3 : (game W V m).E (sliceCount W.pair (fun y =>
      radius (Fintype.card V) < skew y ∧ skew y ≤ t)) ≤ ε)
    (h4 : (game W V m).E (fun X => mask (G X.1) *
      sliceCount W.pair (fun y => t < skew y) X) ≤ ε) :
    (game W V m).E (fun X => mask (G X.1) * risk W X) ≤ 11*ε := by
  have hh := (game W V m).mono (risk_parts W t G)
  simp only [Dist.add,Dist.sub,Dist.left,Dist.const] at hh
  linarith only [hh,h1,h2,h3,h4]

omit [DecidableEq A] in
theorem risk_probability (W : Rules A M k) (G : Table V m k → Prop)
    (h0 : chance (draw V k m) (fun x => ¬G x) ≤ ε)
    (h1 : (game W V m).E (fun X => mask (G X.1) * risk W X) ≤ 11*ε)
    (hr : 0 < r) :
    chance (game W V m) (fun X => r < risk W X) ≤ ε + 11*ε/r := by
  let F (X : Sample V M m k) := ¬G X.1
  let H (X : Sample V M m k) := G X.1 ∧ r < risk W X
  have hs : chance (game W V m) F ≤ ε := by
    simpa only [F,game,chance,Dist.prod_E,Dist.const] using! h0
  have ht : chance (game W V m) H ≤ 11*ε/r := by
    refine le_trans (markov _ (f := fun X => mask (G X.1) * risk W X)
      (fun X => mul_nonneg (mask_nn _) (risk_nn ..)) hr ?_)
        (div_le_div_of_nonneg_right h1 hr.le)
    rintro X ⟨hx,h⟩
    rw [keep hx,one_mul]
    exact h.le
  refine le_trans (chance_mono _ ?_) ((chance_pair _ F H).trans (add_le_add hs ht))
  intro X hx
  by_cases hg : G X.1
  · exact Or.inr ⟨hg,hx⟩
  exact Or.inl hg

end
end UE


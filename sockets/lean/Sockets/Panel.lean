module
public import Sockets.Modulus

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Trial (Config S n)}
  {J : Type} [Fintype J] [DecidableEq J] {T : I → Dist (Wire n k)}
variable [DecidableEq Y] {hA : (free A).Nonempty} {s : I → Wire n k}

variable [Fintype Q] [Nonempty S] [NeZero n] {η h : ℝ}
  {f : (Fin k → Trial Q) → Dist (I → Q) → ℝ}

structure PanelTest (f : (Fin k → Trial Q) → Dist (I → Q) → ℝ) (C η a : ℝ) : Prop where
  ct : Continuous (Function.uncurry f)
  size : ∀ μ p, |f μ p| ≤ C
  osc : ∀ μ p q, |f μ p - f μ q| ≤ η + a * diff p q

def panel (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (N : ℕ) (s : I → Wire n k) (f : (Fin k → Trial Q) → Dist (I → Q) → ℝ) :=
  (wireLaw n tag).E fun e => av (netLaw M A e N) fun q =>
    f (population M hA e q) (collect M q (e.val ∘ s))

def sampled (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (N : ℕ) (c : I → Fin k) (f : (Fin k → Trial Q) → Dist (I → Q) → ℝ) :=
  (wireLaw n tag).E fun e => (draws hA e c).E fun w =>
    av (netLaw M A e N) fun q => f (population M hA e q) (splitLaw M q w)

/-- The finite sample from prescribed empty slots can be coupled to
    independent sockets drawn from the realized posterior population. -/
theorem Ready.panel_bound [NeZero N] (r : Ready M tag b) (v : Legal A b)
    (hs : Function.Injective s) (hd : ∀ i, (s i).1 ∈ free A) (hc : 0 ≤ C)
    (ha : 0 ≤ a) (hf : PanelTest f C η a)
    (hδ : 0 < δ) (hz : δ*n ≤ (free A).card) (hA : (free A).Nonempty) :
    |panel M tag hA N s f - sampled M tag hA N (Prod.snd ∘ s) f| ≤
      2*C * (Fintype.card I * (Fintype.card I*((free A).card:ℝ)⁻¹)) +
        (η + a * panelError S k (Fintype.card I) N δ) := by
  let G (e : Design n tag) (w : I → Wire n k) :=
    av (netLaw M A e N) fun q => f (population M hA e q) (collect M q w)
  have hc' (e : Design n tag) (w : I → Wire n k) :
      Continuous fun q => f (population M hA e q) (collect M q w) :=
    hf.ct.comp ((population_ct _ _ _).prodMk (Dist.image_ct _))
  have hg (e w) : |G e w| ≤ C := av_bound _ (hc' e w) fun _ => hf.size _ _
  have hm (e σ : Design n tag) (hh : ∀ x, x.1 ∉ free A → σ.val x = x) (w) :
      G (e*σ) w = G e w := by
    unfold G netLaw
    rw [population_fixed M hA e hh,net_fixed M A e hh]
  have hx := free_draw' hA hs hd hc G hg hm
  refine (abs_sub_le _ _ _).trans (add_le_add hx ?_)
  unfold sampled
  rw [← Dist.sub]
  refine (wireLaw n tag).abs_bound fun e => ?_
  have hd' := available_factor (r.net_independent v e N) M hA e (Prod.snd ∘ s) hδ hz
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' ha))
  refine E_error _ fun w => av_error _ (hc' e w) ?_ (depart_ct M w) fun _ => hf.osc _ _ _
  exact hf.ct.comp ((population_ct M hA e).prodMk
    (joint_ct.comp (continuous_pi fun _ => cell_ct' _ _)))

omit [DecidableEq Y] [Nonempty S] [NeZero n] in
theorem panel_gain (X : Type) [Fintype X] [DecidableEq X] (Q : Type) [Fintype Q]
    (k : ℕ) (hb : 1 ≤ b) (he : 0 < ε) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ {L : Rate (X → Q)}, Block L b →
      PanelTest (fun _ : Fin k → Trial Q => gain L) C ε a := by
  obtain ⟨C,hC,hc⟩ := phi_cap b
  obtain ⟨a,ha,hh⟩ := gain_modulus (X → Q) hb he
  refine ⟨C,a,hC.le,ha,fun {_} l => ⟨l.gain_ct.comp continuous_snd,fun _ p => ?_,fun _ => hh l⟩⟩
  rw [abs_of_nonneg (l.gain_nn _)]
  exact l.gain_le hc _


omit [NeZero n] [DecidableEq Y] in
theorem reciprocal_small (C : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)⁻¹ ≤ ε := by
  filter_upwards [eventually_positive,enough he C] with n hn h
  rw [← div_eq_mul_inv,div_le_iff₀ (cast_pos n)]
  exact h

theorem Ready.panel_approx (r : Ready M tag b) (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε)
    (hc : 0 ≤ C) (ha : 0 ≤ a) (I : Type) [Fintype I] [DecidableEq I] :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) →
      ∀ A : Sheet Q k n, Legal A b → δ*n ≤ (free A).card →
        ∀ (hA : (free A).Nonempty) (s : I → Wire n k),
          Function.Injective s → (∀ i, (s i).1 ∈ free A) →
          ∀ f, PanelTest f C (ε/3) a →
            |panel M tag hA N s f - sampled M tag hA N (Prod.snd ∘ s) f| ≤ ε := by
  have he' : 0 < ε/3 := by positivity
  have h1 := limit_subsample hδ (reciprocal_small
    (2*C * (Fintype.card I * (Fintype.card I:ℝ))) he')
  have h2 := limit_subsample hh ((panel_small S k (Fintype.card I) δ).const_mul a
    |>.eventually_le_const (show a*0 < ε/3 by linarith))
  filter_upwards [h1,h2] with n hn hs _ N _ hN A v hz hA s hi hd f hf
  refine (r.panel_bound v hi hd hc ha hf hδ hz hA).trans ?_
  rw [← mul_assoc (Fintype.card I:ℝ),← mul_assoc (2*C)]
  linarith [hn _ hz,hs _ hN]

theorem Ready.panel_gains (r : Ready M tag b) (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε)
    (hc : 1 ≤ c) (I : Type) [Fintype I] [DecidableEq I] :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) →
      ∀ A : Sheet Q k n, Legal A b → δ*n ≤ (free A).card →
        ∀ (hA : (free A).Nonempty) (s : I → Wire n k),
          Function.Injective s → (∀ i, (s i).1 ∈ free A) →
          ∀ L, Block L c →
            |panel M tag hA N s (fun _ => gain L) -
              sampled M tag hA N (Prod.snd ∘ s) (fun _ => gain L)| ≤ ε := by
  obtain ⟨C,a,hC,ha,hl⟩ := panel_gain I Q k hc (show 0 < ε/3 by positivity)
  filter_upwards [r.panel_approx hδ hh he hC ha I] with n hn _ N _ hN A v hz hA s hi hd L l
  exact hn N hN A v hz hA s hi hd _ (hl l)

end
end Sockets


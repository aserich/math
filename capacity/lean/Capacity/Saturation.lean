module

public import Capacity.Entry

/-!
Glue the entropy and shift arguments. The data below expose the interface
to the probabilistic model. Counts and entropies may vary with the position:
the proof only needs the same set of senders and information margin.
-/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Chain-rule inputs at one site and one time. δ is the per-batch margin,
A and B the window discrepancies, cost the local cost minus H₀. -/
structure SiteData (I : Finset ι) (δ A B cost : ℝ) where
  μ : ι → Law
  ν : ι → Law
  n : ι → ℝ
  k : ι → ℝ
  h : ι → ℝ
  u : ι → ℝ
  v : ι → ℝ
  d : ι → ℝ
  e : ι → ℝ
  G : ℝ
  hn : ∀ i, 0 ≤ n i
  hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1
  hu : ∀ i, h i ≤ 17/16*u i
  hc : ∀ i, 16/17*(1-u i) ≤ 1-h i
  hv : ∀ i, 0 ≤ v i
  hd : ∀ i, 0 ≤ d i
  he : ∀ i, 0 ≤ e i
  hdu : ∀ i, u i ≤ uAfter (μ i) (ν i) + d i
  hev : ∀ i, v i ≤ vAfter (μ i) (ν i) + e i
  constraints : ∀ S : Finset ι, S ⊆ I → G + (if S = ∅ then 0 else δ) ≤
        ∑ i ∈ I, (if i ∈ S then n i-k i else n i*v i)
  discrepancy : ∑ i ∈ I, 16*n i*(d i+e i) = A+B
  hA : 0 ≤ A
  hB : 0 ≤ B
  potential : (∑ i ∈ I, (n i*totalCorrelation (μ i) (ν i) - k i*h i)) -
       G - A ≤ cost

theorem SiteData.bound {I : Finset ι} {δ A B cost : ℝ} (s : SiteData I δ A B cost)
    (hδ : 0 < δ) {i : ι} (hi : i ∈ I) :
    δ * s.h i - 2*(A+B) ≤ cost := by
  have h := local_mac I s.μ s.ν s.n s.k s.h s.u s.v s.d s.e s.hn s.hh s.hu s.hc s.hv
    s.hd s.he s.hdu s.hev s.constraints s.discrepancy s.hA s.hB s.potential
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (some_user _ _ s.hh hi) hδ.le) _) h

/-- Attain the threshold for any specified user and either of its tags.
Here Z is that tag's Bhattacharyya profile, and reply the check reply
to the same user's punctured bit before averaging over centers. -/
theorem saturation {E : Type*} [Preorder E] {c : Comparison E}
    {w L J T D : ℕ} (hw : 0 < w) (hJ : 0 < J) (hT : 0 < T)
    (p : ℕ → Profile c w) (a b : ℕ → ℕ → ℝ)
    {C δ γ H₀ : ℝ} (hδ : 0 < δ) (hg : γ = δ * (((31:ℝ)⁻¹)^(4*D)/2))
    (width : C/w ≤ γ/4) (span : 4*C*w ≤ J*γ/4)
    (rounds : ((L+J:ℕ):ℝ)*C ≤ T*(w*(γ/4)))
    (top : ∀ t, (p t).cost 0 ≤ H₀)
    (bound : ∀ t i, (p t).value 0 - (p t).value i ≤ C)
    (hn : ∀ t i, 0 ≤ (p t).τ i)
    (hb : ∀ i, c.entropy ((p 0).μ i) ≤ C)
    (he : ∀ i, 0 ≤ c.entropy ((p T).μ i))
    (tick : ∀ t i, (p t).τ i =
        c.entropy ((p t).μ i) - c.entropy ((p (t+1)).μ i))
    (space : ∀ t, (∑ j ∈ range J, (a t (L+j)+b t (L+j))) ≤ 2*C*w)
    {I : Finset ι} (i : ι) (hi : i ∈ I)
    (s : ∀ t z, L ≤ z → SiteData I δ (a t z) (b t z) ((p t).cost z - H₀))
    (Z reply : ℕ → ℕ → ℝ)
    (hz : ∀ t z, 0 ≤ Z t z) (hzsp : ∀ t, Monotone (Z t))
    (hzt : ∀ z, Antitone (fun t ↦ Z t z))
    (hcheck : ∀ t z j, j ∈ range w →
        ∑ k ∈ range w, Z t (z+j-k) ≤ (w:ℝ)*reply t (z+j))
    (hsite : ∀ t z (hl : L ≤ z),
      (((∑ j ∈ range w, reply t (z+j))/(w:ℝ))^D)^2/2 ≤ (s t z hl).h i) :
    Z T L ≤ 2*((31:ℝ)⁻¹)^2 := by
  have pos : 0 < γ := by rw [hg]; positivity
  have htime := time_bound p (L+J) T hb he tick
  obtain ⟨t,ht,z,hzL,_,hcost⟩ :=
    entry hw hJ hT p a b pos width span rounds top bound hn htime space
  by_contra! h
  have hz' : Z T L ≤ Z t z := ((hzt L) ht.le).trans (hzsp t hzL)
  have hr := window_half hw z (Z t) (reply t) (hz t) (hzsp t) (hcheck t z)
  have hlow := punctured_bound (le_refl D) (by linarith only [h,hz',hr]) (hsite t z hzL)
  have hgain := mul_le_mul_of_nonneg_left hlow hδ.le
  rw [← hg] at hgain
  linarith only [hcost,hgain,(s t z hzL).bound hδ hi]

end
end Capacity


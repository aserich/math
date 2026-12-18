module
public import Sockets.Ascent

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t s : ℝ} {μ ν : Fin k → Trial Q}
  {D E : Fin k → Rate Q} {p : Dist Q} {i j : Fin k} {Z : Type} [TopologicalSpace Z]

variable {S : Type} [Fintype S] {M : Model S Q k} {x y : Exposure Q k}

def vacant (Q : Type) (k : ℕ) : Fin k → Rate Q := fun _ => skipObs

@[simp] theorem price_vacant (μ : Fin k → Trial Q) : price μ (vacant Q k) = 0 := by
  simp only [price,vacant,show gain (skipObs (S := Q)) = fun _ => 0 from funext gain_skip,
    av_const,sum_const_zero]

theorem fixed_tangent (h : Sound M b) (r : Allowed x b) (u : Allowed y b)
    (hm : B M x μ = μ)
    (ho : (∀ i, Finer (sent M x μ i) (sent M y μ i)) ∨
      (∀ i, Finer (sent M y μ i) (sent M x μ i))) :
    J M x μ + (y.time-x.time)*H M.factor μ + (price μ y.extra-price μ x.extra) ≤
      J M y μ := by
  have ht := h.F_tangent (h.sent_chan r μ) (h.sent_chan u μ) ho
  change price (B M x μ) (sent M y μ) - price (B M x μ) (sent M x μ) ≤ _ at ht
  rw [hm,price_sent h u,price_sent h r,edgeLine_self h.fac] at ht
  unfold J
  linarith

theorem fixed_support (h : Sound M b) (r : Allowed x b) (u : Allowed y b)
    (hm : B M x μ = μ)
    (ho : (∀ i, Finer (sent M x μ i) (sent M y μ i)) ∨
      (∀ i, Finer (sent M y μ i) (sent M x μ i))) :
    ∃ ν, B M y ν = ν ∧
      J M x μ + (y.time-x.time)*H M.factor μ + (price μ y.extra-price μ x.extra) ≤
      J M y ν := by
  have hx : Either μ (B M y μ) := by
    rcases ho with ho|ho
    · have hq : Ordered (B M x μ) (B M y μ) :=
        h.cavity_mono (h.sent_chan r μ) (h.sent_chan u μ) ho
      rw [hm] at hq
      exact Or.inl hq
    have hq : Ordered (B M y μ) (B M x μ) :=
      h.cavity_mono (h.sent_chan u μ) (h.sent_chan r μ) ho
    rw [hm] at hq
    exact Or.inr hq
  obtain ⟨ν,hν,hj⟩ := h.ascend u hx
  exact ⟨ν,hν,(fixed_tangent h r u hm ho).trans hj⟩

theorem time_order (h : Sound M b) (ht : 0 ≤ t) (hx : y.extra = x.extra + t • vacant Q k)
    (he : y.time+t=x.time) (μ : Fin k → Trial Q) (i : Fin k) :
    Finer (sent M y μ i) (sent M x μ i) := by
  intro f hf
  have hh := mul_le_mul_of_nonneg_left ((message_chan h.fac μ i).base _ hf) ht
  simp only [sent,hx,← he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vacant]
  linarith

theorem backward (h : Sound M b) (r : Allowed x b) (u : Allowed y b)
    (hm : B M x μ = μ) (ht : 0 ≤ t) (hx : y.extra = x.extra + t • vacant Q k)
    (he : y.time+t=x.time) :
    ∃ ν, B M y ν = ν ∧ J M x μ - t*H M.factor μ ≤ J M y ν := by
  obtain ⟨ν,hν,hj⟩ := fixed_support h r u hm (Or.inr (time_order h ht hx he μ))
  rw [hx,price_plus μ x.extra (vacant Q k) (fun i => (r.valid i).toRegular)
    (fun _ => (skip_chan h.ge).toRegular),price_vacant] at hj
  refine ⟨ν,hν,?_⟩
  rw [← he] at hj
  linarith

theorem forward (h : Sound M b) (r : Allowed x b) (u : Allowed y b)
    (hm : B M x μ = μ) (ht : 0 ≤ t) (hd : ∀ i, Chan (D i) b)
    (hx : y.extra + t • vacant Q k = x.extra + t • D)
    (he : y.time=x.time) :
    ∃ ν, B M y ν = ν ∧ J M x μ + t * price μ D ≤ J M y ν := by
  have ho (i) : Finer (sent M x μ i) (sent M y μ i) := by
    intro f hf
    have hh := mul_le_mul_of_nonneg_left ((hd i).base _ hf) ht
    have hj := congrFun (congrFun hx i) f
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vacant] at hj
    simp only [sent,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith
  obtain ⟨ν,hν,hj⟩ := fixed_support h r u hm (Or.inl ho)
  have hc := congrArg (price μ) hx
  rw [price_plus μ y.extra (vacant Q k) (fun i => (u.valid i).toRegular)
    (fun _ => (skip_chan h.ge).toRegular),price_vacant,
    price_plus μ x.extra D (fun i => (r.valid i).toRegular)
    (fun i => (hd i).toRegular)] at hc
  rw [he] at hj
  exact ⟨ν,hν,by linarith⟩

omit [Fintype Q] in
theorem stage_move (Q : Type) (k : ℕ) (s t : ℝ) :
    (stage Q k t).extra = (stage Q k s).extra + (s-t) • vacant Q k := by
  ext i f
  simp only [stage,vacant,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem saturation (h : Sound M b) {c : ℝ} (m : Maximum M (stage Q k 1) c)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {C : ℝ} (hc : ∀ z ∈ Set.Icc 0 b, phi z ≤ C) :
    ∃ μ, B M (stage Q k t) μ = μ ∧ c - (1-t)*C ≤ J M (stage Q k t) μ := by
  obtain ⟨μ,hm,hc',_⟩ := m
  obtain ⟨ν,hν,hj⟩ := backward h (stage_allowed Q k h.ge ⟨zero_le_one,le_rfl⟩)
    (stage_allowed Q k h.ge ht) hm (sub_nonneg.mpr ht.2) (stage_move Q k 1 t)
    (show t + (1-t) = 1 by ring)
  rw [hc'] at hj
  exact ⟨ν,hν,(sub_le_sub_left (mul_le_mul_of_nonneg_left (H_bounds h.fac hc μ).2
    (sub_nonneg.mpr ht.2)) c).trans hj⟩
end
end Sockets


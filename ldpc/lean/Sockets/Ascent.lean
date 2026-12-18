module
public import Sockets.Continuity

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t s : ℝ} {μ ν : Fin k → Trial Q}
  {D E : Fin k → Rate Q} {p : Dist Q} {i j : Fin k} {Z : Type} [TopologicalSpace Z]

variable {S : Type} [Fintype S] {M : Model S Q k} {x y : Exposure Q k}

def price (μ : Fin k → Trial Q) (D : Fin k → Rate Q) :=
  ∑ i, av (μ i) (gain (D i))

theorem price_plus (μ : Fin k → Trial Q) (D E : Fin k → Rate Q) (r : ∀ i, Regular (D i))
    (l : ∀ i, Regular (E i)) (t : ℝ) :
    price μ (D + t • E) = price μ D + t * price μ E := by
  rw [price,price,price,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change av (μ i) (fun q => gain (D i) q + t * gain (E i) q) = _
  rw [av_add (μ i) (r i).gain_ct (g := fun q => t * gain (E i) q)
    (continuous_const.mul (l i).gain_ct),av_left]

theorem price_sent (h : Sound M b) (r : Allowed x b) (μ ν : Fin k → Trial Q) :
    price ν (sent M x μ) = price ν x.extra + x.time * edgeLine M.factor μ ν :=
  price_plus ν x.extra (message M.factor μ) (fun i => (r.valid i).toRegular)
    (fun i => (message_chan h.fac μ i).toRegular) x.time

/-- The factor, site and diagonal identities for a prescribed-degree batch. -/
theorem Sound.bethe (h : Sound M b) (r : Allowed x b) :
    Bethe Ordered (B M x) (J M x) (fun μ => F M (sent M x μ))
      (fun μ => x.time * H M.factor μ) (fun μ ν => x.time * edgeLine M.factor μ ν) := by
  constructor
  · intro μ
    rw [J,edgeLine_self h.fac]
    ring
  · intro μ ν hm
    rw [edgeLine_self h.fac,← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left (H_tangent h.fac hm) r.time.1
  intro μ ν ho
  have ht := h.F_tangent (h.sent_chan r μ) (h.sent_chan r ν)
    (ho.imp (h.sent_mono r) (h.sent_mono r))
  change price (B M x μ) (sent M x ν) - price (B M x μ) (sent M x μ) ≤ _ at ht
  rw [price_sent h r,price_sent h r,add_sub_add_left_eq_sub] at ht
  exact ht

theorem Sound.step (h : Sound M b) (r : Allowed x b) (he : ν = B M x μ)
    (ho : Either μ ν) : J M x μ ≤ J M x ν := (h.bethe r).step he ho

theorem Sound.ascend (h : Sound M b) (r : Allowed x b) (ho : Either μ (B M x μ)) :
    ∃ ν, B M x ν = ν ∧ J M x μ ≤ J M x ν :=
  (h.bethe r).ascend (trialOrder Q).pi (h.B_ct r) (h.J_ct r) (h.B_mono r) ho

theorem Sound.maximum (h : Sound M b) (r : Allowed x b) : ∃ c, Maximum M x c := by
  obtain ⟨μ,he,_⟩ := h.ascend r (μ := fun i => pureLaw (slotPrior M i))
    (Or.inl fun i => (h.B_bary r _ i).bottom)
  obtain ⟨ν,hf,hm⟩ := (isClosed_eq (h.B_ct r) continuous_id).isCompact.exists_isMaxOn
    ⟨μ,he⟩ (h.J_ct r).continuousOn
  exact ⟨_,ν,hf,rfl,fun _ hn => hm hn⟩

theorem Maximum.le {c : ℝ} (m : Maximum M x c) (h : B M x μ = μ) : J M x μ ≤ c := by
  obtain ⟨_,_,_,hm⟩ := m
  exact hm μ h

theorem Maximum.comparable {c : ℝ} (m : Maximum M x c) (h : Sound M b) (r : Allowed x b)
    (ho : Either μ (B M x μ)) : J M x μ ≤ c := by
  obtain ⟨ν,hν,hj⟩ := h.ascend r ho
  exact hj.trans (m.le hν)
end
end Sockets


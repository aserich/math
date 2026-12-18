module
public import Sockets.Regrouping

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q : Type} {k d m : ℕ} {a b c h A B : ℝ} {v : Fin k → Fin d}
  {i : Fin d} {j : Fin k} {D E : Fin k → Rate Q} {L K : Fin d → Rate Q}

theorem keep_omit (v : Fin k → Fin d) (D : Fin k → Rate Q) (i : Fin d) (j : Fin k) :
    keepFor v (omitAt D j) i = omitAt (keepFor v D i) j := by
  funext l
  by_cases e : l = j <;> simp [keepFor,omitAt,e]

theorem lift_omit (v : Fin k → Fin d) (D : Fin k → Rate Q) (j : Fin k) :
    liftTo v (omitAt D j) = omitAt (liftTo v D) j := by
  funext l
  by_cases e : l = j <;> simp [liftTo,omitAt,e]

variable [Fintype Q] {p : Fin d → Dist Q}

theorem sites_pay (v : Fin k → Fin d) (ha : 1 ≤ a) (h : ∀ i, Chan (L i) a)
    (hb : 1 ≤ b) (r : ∀ j, Chan (D j) b) (p : Fin d → Dist Q) :
    single (joint p) (testRow L) (liftTo v D) = ∑ i, gain (sites v L D i) (p i) := by
  rw [single,same_gain (site_regroup v ha h hb r)]
  exact gain_testRow (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hb)) (site_chan v h hb r) p

theorem sites_out (v : Fin k → Fin d) (ha : 1 ≤ a) (h : ∀ i, Chan (L i) a)
    (hb : 1 ≤ b) (r : ∀ j, Chan (D j) b) (p : Fin d → Dist Q) (i : Fin d) :
    project (joint p) (fun z => z i)
      (out (joint p) (testRow L ⋆ₛ stack (liftTo v D))) = out (p i) (sites v L D i) := by
  have hx (j) : Chan (liftTo v D j) b := (r j).lift_map _
  have hx' : 1 ≤ a*b^k := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hb)
  rw [same_out ((testRow_chan ha h).both (stack_chan hb hx))
    (testRow_chan hx' (site_chan v h hb r)) (site_regroup v ha h hb r)]
  exact project_product hx' (site_chan v h hb r) p i

theorem sites_hole (v : Fin k → Fin d) (ha : 1 ≤ a) (h : ∀ i, Chan (L i) a)
    (hb : 1 ≤ b) (r : ∀ j, Chan (D j) b) (p : Fin d → Dist Q) (j : Fin k) :
    project (joint p) (fun z => z (v j))
      (hole (joint p) (testRow L) (liftTo v D) j) =
    hole (p (v j)) (L (v j)) (keepFor v D (v j)) j := by
  simp only [hole,← lift_omit,sites_out v ha h hb (omit_chan hb r j),sites,keep_omit]

omit [Fintype Q] in
theorem convex_chan {R : Rate Q} {t : ℝ} (h : Chan R b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Chan ((1-t) • skipObs + t • R) b :=
  (skip_chan h.ge).mix h (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem Offset.dilute {R P : Rate Q} {t : ℝ} (h : Offset R P c)
    (r : Chan R a) (s : Chan P b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Offset ((1-t) • skipObs + t • R) ((1-t) • skipObs + t • P) (t*c) := by
  constructor
  · intro p
    have hc := h.pay p
    unfold gain at *
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc]
    ring
  intro p
  apply av_ext
  intro f hf
  have hc := congrArg (fun μ => av μ f) (h.law p)
  rw [r.out_test _ hf,s.out_test _ hf] at hc
  rw [(convex_chan r ht).out_test _ hf,(convex_chan s ht).out_test _ hf]
  simp only [Pi.add_apply,Pi.smul_apply,hc]

theorem Offset.adjoin {R : Rate S} [Fintype S] {U V : Rate S} (h : Offset U V c)
    (l : Chan R a) (r : Chan U b) (s : Chan V B) :
    Offset (R ⋆ₛ U) (R ⋆ₛ V) c := by
  simpa only [zero_add] using (Offset.refl _).times h l l r s

end
end Sockets


module
public import ModuleSAT.Damping

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}

structure Thin (D : ℕ → ℕ) : Prop where
  sparse : Density D 0
  grows : Tendsto D atTop atTop

def Vanishes (u : ℕ → ℝ) := Tendsto u atTop (𝓝 0)

theorem Vanishes.bound (h : Vanishes v') (he : ∀ᶠ i in atTop, |u' i| ≤ v' i) :
    Vanishes u' :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he h)

theorem Vanishes.add (h : Vanishes u') (he : Vanishes v') :
    Vanishes (fun n => u' n + v' n) := by
  unfold Vanishes at *
  simpa only [add_zero] using h.add he

theorem Vanishes.sub (h : Vanishes u') (he : Vanishes v') :
    Vanishes (fun n => u' n - v' n) := by
  unfold Vanishes at *
  simpa only [sub_zero] using h.sub he

theorem Vanishes.mul (h : Vanishes u') (he : Tendsto v' atTop (𝓝 b)) :
    Vanishes (fun n => u' n * v' n) := by
  unfold Vanishes at *
  simpa only [zero_mul] using h.mul he

theorem Vanishes.left (h : Vanishes u') (b : ℝ) : Vanishes (fun n => b * u' n) := by
  unfold Vanishes at *
  simpa only [mul_zero] using h.const_mul b

theorem Vanishes.right (h : Vanishes u') (b : ℝ) : Vanishes (fun n => u' n * b) :=
  h.mul tendsto_const_nhds

theorem Vanishes.congr (h : Vanishes u') (he : ∀ᶠ n in atTop, u' n = v' n) :
    Vanishes v' := Tendsto.congr' he h

theorem qn_vanish : Vanishes qn :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (fun n : ℕ => show (n:ℝ) ≤ n+1 from by simp) tendsto_natCast_atTop_atTop)

theorem Density.q (h : Density M t) :
    Tendsto (fun n => M n * qn n) atTop (𝓝 t) := by
  simpa only [qn,mul_one_div] using h.next

theorem Thin.q (h : Thin D) : Vanishes (fun n => D n * qn n) := h.sparse.q

theorem budget_vanish (G : Type) [AddCommGroup G] [Finite G] (k : ℕ)
    (h : Tendsto D atTop atTop) : Vanishes (fun n => budget G k (D n)) := by
  have he : Vanishes (fun n => qn (D n)) := (show Tendsto qn atTop (𝓝 0) from qn_vanish).comp h
  simpa only [budget,qn,mul_one_div] using
    (he.left ((k+1:ℝ)*log (Nat.card G))).left (1+k/log (2:ℝ))

theorem approx_vanish (k : ℕ) (h : Density M t) :
    Vanishes (fun n => approxError k n (M n) t) := by
  have ha : Vanishes (fun n => |M n * qn n - t|) := by
    simpa only [Vanishes,sub_self,abs_zero] using (h.q.sub_const t).abs
  exact ((qn_vanish.mul h.q).right ((k:ℝ)^2) |>.add (ha.right k)).congr
    (Eventually.of_forall fun n => by unfold approxError;ring)

theorem weighted_remainder (G : Type) [AddCommGroup G] [Finite G] (k : ℕ)
    (h : Density M t) (hd : Thin D) (a b : ℝ) :
    Vanishes (fun n => M n * remainder G n k (D n) a b) := by
  have hg := budget_vanish G k hd.grows
  exact (((qn_vanish.mul h.q).right ((k:ℝ)^2 * a)).add ((hg.left b).mul h.q)).congr
    (Eventually.of_forall fun n => by unfold remainder;ring)

theorem signal_vanish (G : Type) [AddCommGroup G] [Finite G] (k : ℕ)
    (h : Density M t) (hd : Thin D) (a : ℝ) :
    Vanishes (fun n => M n * signalError G n k (D n) a) := by
  have he := weighted_remainder G k h hd (2*a) (k * (2 * stick a))
  have hg := budget_vanish G k hd.grows
  exact (he.add ((hg.left (stick (2*a*(k*(k+1:ℝ))))).mul h.q)).congr
    (Eventually.of_forall fun n => by unfold signalError;ring)

theorem test_vanish (G : Type) [AddCommGroup G] [Finite G] (k : ℕ)
    (h : Density M t) (hd : Thin D) (a b : ℝ) :
    Vanishes (fun n => testError G n k (M n) (D n) a b) := by
  have he := signal_vanish G k h hd (2*a*(1+b*(k*(k+1:ℝ))))
  exact (((qn_vanish.left 2).left a |>.add (hd.q.right (2*a))).add he).congr
    (Eventually.of_forall fun n => by unfold testError qn;ring)

theorem rank_vanish (G F : Type) [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F]
    (k : ℕ) (h : Density M t) (hd : Thin D) :
    Vanishes (fun n => M n * rankError G F n k (D n) (M n)) := by
  have he := weighted_remainder G k h hd (log (Nat.card F)) (2*k*log (Nat.card F))
  have hg := (budget_vanish G k hd.grows).left (stick (rateA F k))
  exact (he.add ((hg.add (signal_vanish G k h hd (rateA F k))).mul h.q)).congr
    (Eventually.of_forall fun n => by unfold rankError freezeError;ring)

end
end ModuleSAT


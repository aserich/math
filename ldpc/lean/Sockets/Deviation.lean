module
public import Sockets.Pinning

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}
variable {I T : Type} {f g : (S → ℝ) → ℝ}

variable [Fintype S] {p q : Dist S} {c C : ℝ}

variable {U V : I → Rate S} {μ ν : Trial S} {m l : ℕ}

variable [Fintype I] {w : Dist I} {P : Rate S}

def absLog (p : Dist S) (L : Rate S) (c : ℝ) :=
  planted p L fun v => |evidence p v - c|

def adGain (p : Dist S) (L K : Rate S) (c : ℝ) :=
  av (out p L) fun q => |gain K q - c|

theorem Block.predict (r : Block L a) (s : Block K b) (p : Dist S) (c d : ℝ) :
    adGain p L K (d-c) ≤ absLog p (L ⋆ₛ K) d + absLog p L c := by
  let h := r.plant p
  have he (u) : |gain K (revise p u) - (d-c)| ≤
      planted (revise p u) K (fun v =>
        |evidence p u + evidence (revise p u) v - d|) + |evidence p u - c| := by
    let t := s.plant (revise p u)
    have hw := t.abs_le (fun v => evidence p u + evidence (revise p u) v - d)
    rw [t.sub,t.const,t.add,t.const,s.planted_log] at hw
    rw [show gain K (revise p u) - (d-c) =
      (evidence p u + gain K (revise p u) - d) - (evidence p u - c) by ring]
    exact (abs_sub _ _).trans (add_le_add hw le_rfl)
  have hc : Continuous fun q => |gain K q - (d-c)| := (s.gain_ct.sub continuous_const).abs
  rw [adGain,r.post p hc,absLog,absLog,plant_times r s p,
    r.iterated s p (fun _ z => |z-d|),← h.add]
  exact h.mono he

def prize (p : Dist S) (L K : Rate S) := av (out p L) (gain K)

def meanPrize (w : Dist I) (p : Dist S) (U V : I → Rate S) :=
  w.E fun i => prize p (U i) (V i)

def innerError (w : Dist I) (p : Dist S) (U V : I → Rate S) (c : ℝ) :=
  w.E fun i => adGain p (U i) (V i) c

theorem gain_pick (w : Dist I) (U : I → Rate S) (p : Dist S) :
    gain (pick w U) p = w.E fun i => gain (U i) p := rfl

theorem diff_pick (w : Dist I) (r : ∀ i, Block (U i) a) (s : ∀ i, Block (V i) b)
    (p : Dist S) : gain (pick w (fun i => U i ⋆ₛ V i)) p - gain (pick w U) p =
      meanPrize w p U V := by
  rw [gain_pick,gain_pick,← w.sub]
  exact w.eq fun i => by rw [(r i).chain (s i).toChan,add_sub_cancel_left];rfl

theorem innerError_le (w : Dist I) (r : ∀ i, Block (U i) a) (s : ∀ i, Block (V i) b)
    (p : Dist S)
    (hx : spread (planted p (pick w U)) (evidence p) ≤ C)
    (hy : spread (planted p (pick w fun i => U i ⋆ₛ V i)) (evidence p) ≤ C) :
    innerError w p U V (meanPrize w p U V) ≤ 2*√C := by
  obtain ⟨i⟩ := inhabited_of_prior w
  have ha := pick_block w (r i).ge r
  have hb := pick_block w ((r i).times (s i)).ge fun i => (r i).times (s i)
  rw [← diff_pick w r s p,innerError,two_mul]
  refine (w.mono (fun i => (r i).predict (s i) _ _ _)).trans ?_
  rw [w.add]
  exact add_le_add (hb.log_deviation p hy) (ha.log_deviation p hx)

theorem adGain_compare (r : Block K a) (s : Block M b)
    (p : Dist S) (L : Rate S) (m : ℕ) (h : ∀ q, m * gain K q ≤ gain M q) (c d : ℝ) :
    m * adGain p L K c ≤ adGain p L M d + (prize p L M - m * prize p L K) + |d - m*c| := by
  let A (q : Dist S) := |gain M q - d|
  let B (q : Dist S) := gain M q - m * gain K q
  have hA : Continuous A := (s.gain_ct.sub continuous_const).abs
  have hB : Continuous B := s.gain_ct.sub (continuous_const.mul r.gain_ct)
  have he (q : Dist S) : (m:ℝ) * |gain K q - c| ≤ A q + B q + |d - m*c| := by
    conv_lhs => rw [← abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)),← abs_mul]
    unfold A B
    exact abs_le.mpr ⟨by linarith [neg_le_abs (gain M q - d),neg_le_abs (d-m*c),h q],
      by linarith [le_abs_self (gain M q-d),le_abs_self (d-m*c),h q]⟩
  have hv := av_mono (out p L) (continuous_const.mul (r.gain_ct.sub continuous_const).abs)
    ((hA.add hB).add continuous_const) he
  change av (out p L) (fun q => (m:ℝ) * |gain K q - c|) ≤ av (out p L)
    (fun q => A q + B q + |d-m*c|) at hv
  rw [av_left,av_add _ (f := fun q => A q + B q) (hA.add hB) continuous_const,av_const,
    av_add _ hA hB] at hv
  unfold B at hv
  rw [av_sub _ (g := fun q => (m:ℝ)*gain K q) s.gain_ct (continuous_const.mul r.gain_ct),av_left] at hv
  exact hv
end
end Sockets


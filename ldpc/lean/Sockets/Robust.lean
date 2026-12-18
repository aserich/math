module
public import Sockets.GainClose

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q Y : Type} [Fintype S] [Fintype T] {k d m n : ℕ} {a b c h A B t δ ε η : ℝ}
  {L K U V : Rate S} {D E : Fin k → Rate S} {u : Fin k → ℝ}

variable [Fintype Q] [DecidableEq Y] {M : Model S Q k} {tag : Fin k → Y}
  {W W' : Rate (Config Q k)}

def modify (M : Model S Q k) (U : Rate S) (W : Rate (Config Q k)) : Model S Q k :=
  { M with localObs := U, factor := W }

omit [DecidableEq Y] [Fintype Q] in
theorem Sound.modify (l : Sound M a) (r : Chan U b) (s : Chan W b) :
    Sound (Sockets.modify M U W) b := ⟨r,s,l.sym⟩

omit [DecidableEq Y] in
theorem node_change (h : GainClose U M.localObs ε) (g : GainClose W M.factor η)
    (l : Sound M a) (r : Chan U b) (s : Chan W b) (e : Design n tag) :
    GainClose (network (modify M U W) (fun _ => .live) e)
      (network M (fun _ => .live) e) (n*(ε+η)) := by
  let v (i : Fin n) (z : Config S n) := z i
  have hr (i : Fin n) := r.lift_map (v i)
  have hl (i : Fin n) := l.loc.lift_map (v i)
  have hs (i : Fin n) := s.lift_map (readRow M e i)
  have ht (i : Fin n) := l.fac.lift_map (readRow M e i)
  have H := GainClose.many (u := fun _ => ε) (fun i => h.pullback (v i)) r.ge l.ge hr hl
  have G := GainClose.many (u := fun _ => η) (fun i => g.pullback (readRow M e i)) r.ge l.ge hs ht
  have he := H.both G (stack_chan r.ge hr) (stack_chan l.ge hl)
    (stack_chan r.ge hs) (stack_chan l.ge ht)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_add] using! he

omit [DecidableEq Y] in
theorem density_change (h : GainClose U M.localObs ε) (g : GainClose W M.factor η)
    (l : Sound M a) (r : Chan U b) (s : Chan W b) (he : 0 ≤ ε+η) (tag : Fin k → Y) (n : ℕ) :
    |density (modify M U W) tag n - density M tag n| ≤ ε+η := by
  by_cases hn : n=0
  · simpa [density,hn] using he
  rw [density,density,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ n by positivity),
    div_le_iff₀ (by positivity),mul_comm]
  unfold totalGain
  rw [← Dist.sub]
  exact (wireLaw n tag).abs_bound fun e => node_change h g l r s e _

variable [Nonempty Q] [Nonempty S]

theorem maximum_change (h : GainClose U M.localObs ε) (g : GainClose W M.factor η)
    (l : Ready M tag a) (r : Ready (modify M U W) tag b)
    (hx : Maximum (modify M U W) (stage Q k 1) A) (hy : Maximum M (stage Q k 1) B)
    (he : 0 ≤ ε+η) : |A-B| ≤ ε+η :=
  le_of_tendsto ((r.limit hx).sub (l.limit hy)).abs (Eventually.of_forall
    (density_change h g l.sound r.loc.toChan r.fac.toChan he tag))

end
end Sockets


module
public import Sockets.TypedEntropy

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

theorem Block.entropy_identity {S : Type} [Fintype S] {L : Rate S} (l : Block L a)
    (p : Dist S) :
    L (fun v => weighted p entropy ((p : S → ℝ)*v)) = entropy p - informationGiven p L := by
  rw [← l.out_test p entropy_ct]
  change remaining p L = _
  rw [l.site_entropy,information_identity l,known_atoms,funext (trueCost_atom l.toChan)]
  ring

namespace Profile

def posteriorEntropy (P : Profile Q Y d m k) (n : ℕ) :=
  let p := iid P.model.prior n
  ((wireLaw n P.tag).E fun e => network P.model (full Q k n) e
    (fun v => weighted p entropy ((p : Config (Config Q d) n → ℝ)*v))) / n / d

theorem Good.posterior_eq (l : P.Good b) (n : ℕ) [NeZero n] :
    P.posteriorEntropy n = P.priorEntropy - P.information n := by
  have he : entropy (iid P.model.prior n) = n * (∑ i, entropy (P.prior i)) := by
    have hh : entropy P.model.prior = ∑ i, entropy (P.prior i) := entropy_joint _
    rw [← hh]
    simpa using! entropy_joint (fun _ : Fin n => P.model.prior)
  have hc (e : Design n P.tag) := (l.ready.net (legal_full l.ready.ge) e).entropy_identity (iid P.model.prior n)
  simp only [posteriorEntropy,hc,he,Dist.sub,Dist.const,sub_div,
    mul_div_cancel_left₀ _ (cast_pos n).ne']
  rfl

theorem offset_continuous (P : Profile Q Y d m k) : Continuous P.offset :=
  continuous_const.sub ((continuous_const.add (continuous_id.mul continuous_const)).div_const _)

theorem Good.uncertainty_formula [NeZero d] [Nonempty Q] (l : P.Good b) :
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ μ, P.identityLaw t μ ∧ P.uncertainty t μ = C t ∧
        ∀ ν, P.identityLaw t ν → P.uncertainty t ν ≤ C t) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) ∧ Tendsto P.posteriorEntropy atTop (𝓝 (C 1)) := by
  obtain ⟨C,hC,hs,hl⟩ := l.formula
  refine ⟨fun t => P.offset t + C t,fun t ht => ?_,
    (P.offset_continuous.continuousWithinAt.tendsto.add hs),?_⟩
  · obtain ⟨μ,hμ,hj,hm⟩ := hC t ht
    refine ⟨μ,(l.identity_iff ht).mpr hμ,by rw [l.entropy_value ht hμ,hj],fun ν hν => ?_⟩
    have hx := (l.identity_iff ht).mp hν
    rw [l.entropy_value ht hx]
    exact add_le_add_right (hm ν hx) _
  obtain ⟨c,_,hy,hi⟩ := l.information_limit
  have h1 : P.offset 1 + C 1 = P.priorEntropy - (P.conditional - c) := by
    rw [l.offset_one,tendsto_nhds_unique hl hy]
    ring
  dsimp only
  rw [h1]
  apply (tendsto_const_nhds.sub hi).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact (l.posterior_eq n).symm

end Profile

end
end Sockets


module
public import Planting.Four

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}
variable {e : Ports n d ≃ Ports m k} {i j : Fin n} {u v w : Fin m}

theorem touches (e : Ports n d ≃ Ports m k) (i : Fin n) (x : Fin d) :
    toNode e i x ∈ row (adj e) i := row_mem.mpr ⟨x,rfl⟩

theorem no_two_implies_simple (he : NoCycles 2 e) : Simple e := by
  refine NoCycles.isSimple fun T ht => he T ?_
  obtain ⟨hc,hl⟩ := in_short.mp ht
  exact in_short.mpr ⟨hc,hl.trans (by decide)⟩

theorem no_four (hd : 2 ≤ d) (he : NoCycles 2 e) :
    Function.Injective (row (adj e)) := by
  intro i j heq
  have hs := no_two_implies_simple he
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  by_contra hij
  obtain ⟨T,ht,ha,_⟩ := four hij (hs i |>.ne (show a ≠ b by unfold a b; simp))
    (touches e i a) (touches e i b) (heq ▸ touches e i a) (heq ▸ touches e i b)
  exact he T ht ha

/-- Two duplicate edges of size at least three force two intersecting
four-cycles. Only qualitative spacing is needed. -/
theorem no_duplicates (hd : 3 ≤ d) (hs : Simple e) (he : Spaced 2 e) :
    Function.Injective (row (adj e)) := by
  intro i j heq
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  let c : Fin d := ⟨2,by omega⟩
  have hab := (hs i).ne (show a ≠ b by unfold a b; simp)
  have hac := (hs i).ne (show a ≠ c by unfold a c; simp)
  have hbc := (hs i).ne (show b ≠ c by unfold b c; simp)
  by_contra hij
  obtain ⟨T,ht,hT,⟨p,hp,hpi,_⟩,hends⟩ := four hij hab (touches e i a)
    (touches e i b) (heq ▸ touches e i a) (heq ▸ touches e i b)
  obtain ⟨U,hu,hU,⟨q,hq,hqi,hqc⟩,_⟩ := four hij hac (touches e i a)
    (touches e i c) (heq ▸ touches e i a) (heq ▸ touches e i c)
  have hf := he T ht hT U hu hU (fun ha => (ha q hq p hp).1 (hqi.trans hpi.symm))
  exact (hends q (hf hq)).elim (fun h => hac (h.symm.trans hqc)) (fun h => hbc (h.symm.trans hqc))

end
end Occupy.Dual

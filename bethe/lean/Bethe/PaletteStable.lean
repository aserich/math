module
public import Bethe.PaletteLaw

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Bethe.Tree MeasureTheory
variable {T : Bethe.Tree} {d : ℕ} {W c ε : ℝ}

theorem stable (hd : T.Cap d) (hW : T.Bounded W) (hc : 0 < c) (he : 0 < ε) :
    ∃ (P : Paint) (n : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ S : Bethe.Tree, S.Cap d → S.Bounded W → S.Within T P (n+1) δ →
      S.best c ≤ T.best c + ε := by
  have ha : 0 < ε/6 := by positivity
  obtain ⟨D⟩ := scheme_exists hc W d ha
  obtain ⟨P,hP⟩ := fine_exists W D.level.pos
  obtain ⟨Q,rfl,hm⟩ := hP.extend hW.1
  by_contra! hn
  choose U hv hu hw hb using fun n => hn Q.toPaint n (bias n) (bias_pos n)
  have ho : T.Observes U Q.toPaint := by
    intro r f hf
    apply Metric.tendsto_nhds.mpr
    intro a h
    filter_upwards [eventually_ge_atTop r,bias_lim.eventually_lt_const (half_pos h)] with n hn hh
    rw [Real.dist_eq]
    have ht := (hw n).apply zero_le_one (Nat.le_succ_of_le hn)
      (H:=fun _ => True) trivial trivial (fun S _ v => f (S.code Q.toPaint r v))
      (fun _ _ _ => hf _) (fun _ _ _ _ _ _ eq => congrArg f eq)
    exact ht.trans_lt (by linarith)
  have ht := D.tendsto hc hW hd hu hv hm ho
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht _ ha).exists
  rw [Real.dist_eq,abs_lt] at hn
  have h₁ := (abs_le.mp (D.score hc hW hd ha hm)).1
  have h₂ := (abs_le.mp (D.score hc (hu n) (hv n) ha hm)).2
  linarith only [h₁,h₂,hn.2,hb n,he]
end
end Bethe.PaletteCount

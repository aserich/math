module
public import Bethe.BoxLimit

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {v : T.V} {x : T.V × Ω} {i j r k s n d : ℕ} {P : Paint} {Q : Palette}
  {c W δ a ε L : ℝ} (F : T.Decision)


theorem fields_int (hW : T.Bounded W) : Integrable T.b T.μ :=
  int_bound T.mb fun v => by rw [abs_of_nonneg (T.hb _)];exact hW.2.1 _

theorem bonus_abs (hc : 0 < c) (k : ℕ) (v : T.V) :
    |T.localBonus c k v| ≤ log (1+c) := by
  obtain ⟨hl,hu⟩ := T.bonus_bounds hc k v
  rw [abs_of_nonneg hl]
  exact hu.trans (T.corr_bounds hc v).2

theorem bonus_int (hc : 0 < c) (k : ℕ) : Integrable (T.localBonus c k) T.μ :=
  int_bound (T.bonus_meas c k) (fun v => bonus_abs hc k v)

theorem Bounded.seeds (hW : T.Bounded W) : T.seeds.Bounded W :=
  ⟨hW.1,fun v => hW.2.1 v.1,fun v => hW.2.2 v.1⟩

namespace Decision
def returns (c : ℝ) (k : ℕ) (x : T.V × Ω) :=
  T.b x.1 + F.opened.localBonus c k x + T.seeds.star F.pay x / 2

def short (c : ℝ) (k : ℕ) := ∫ x, F.returns c k x ∂T.seeds.μ

theorem total_int (hc : 0 < c) (hW : T.Bounded W) : Integrable (F.gain c) T.seeds.μ :=
  (fields_int hW.seeds).add (F.opened.corr_int hc)

theorem returns_int (hc : 0 < c) (hW : T.Bounded W) (hf : F.finiteScore) (k : ℕ) :
    Integrable (F.returns c k) T.seeds.μ :=
  ((fields_int hW.seeds).add (bonus_int (T:=F.opened) hc k)).add
    (Integrable.div_const hf 2)

theorem short_eq (hc : 0 < c) (hW : T.Bounded W) (hf : F.finiteScore) (k : ℕ) :
    F.short c k = (∫ x, T.seeds.b x ∂T.seeds.μ) +
      (∫ x, F.opened.localBonus c k x ∂T.seeds.μ) +
      (∫ x, T.seeds.star F.pay x ∂T.seeds.μ) / 2 := by
  have hb : Integrable (F.opened.localBonus c k) T.seeds.μ := bonus_int hc k
  unfold short returns
  erw [integral_add ((fields_int hW.seeds).add hb) (Integrable.div_const hf 2),
    integral_add (fields_int hW.seeds) hb,integral_div]

theorem value_eq (hc : 0 < c) (hW : T.Bounded W) :
    F.value c = (∫ x, T.seeds.b x ∂T.seeds.μ) +
      (∫ x, F.opened.correction c x ∂T.seeds.μ) +
      (∫ x, T.seeds.star F.pay x ∂T.seeds.μ) / 2 := by
  unfold value gain
  erw [integral_add (fields_int hW.seeds)
    (show Integrable (F.opened.correction c) T.seeds.μ from F.opened.corr_int hc)]

theorem short_value (hc : 0 < c) (hW : T.Bounded W) (hf : F.finiteScore) (k : ℕ) :
    F.short c k ≤ F.value c := by
  rw [F.short_eq hc hW hf,F.value_eq hc hW]
  exact add_le_add (add_le_add le_rfl (integral_mono (bonus_int hc _) (F.opened.corr_int hc)
    (fun v => (F.opened.bonus_bounds hc _ v).2))) le_rfl

theorem value_short (hc : 0 < c) (hW : T.Bounded W) (hf : F.finiteScore) (hk : 0 < k) :
    F.value c ≤ F.short c k + log (1+c)/k := by
  have hh := integral_mono (F.opened.corr_int hc)
    (show Integrable (fun x => F.opened.localBonus c k x + log (1+c)/k) T.seeds.μ from
      (bonus_int (T:=F.opened) hc k).add (integrable_const _)) (F.opened.bonus_error hc hk)
  rw [integral_add (bonus_int hc k) (integrable_const _)] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  rw [F.short_eq hc hW hf,F.value_eq hc hW]
  linarith! only [hh]

theorem by_short (hc : 0 < c) (hW : T.Bounded W) (hf : F.finiteScore)
    (h : ∀ k, 0 < k → F.short c k ≤ L) : F.value c ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hl := log_pos (show 1 < 1+c by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt (log (1+c)/ε)
  have hk' : 0 < (k:ℝ) := (div_pos hl hε).trans hk
  have hp : 0 < k := by exact_mod_cast hk'
  exact (F.value_short hc hW hf hp).trans (add_le_add (h k hp) (by
    rw [div_le_iff₀ hk',mul_comm];exact ((div_lt_iff₀ hε).mp hk).le))

end Decision
end
end Bethe.Tree

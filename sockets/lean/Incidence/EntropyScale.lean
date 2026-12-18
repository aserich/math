module
public import Incidence.EntropyOrder
public import Incidence.BaseMatrix

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


variable {ε δ : ℝ} {n : ℕ}

def labels (he : ε ∈ Pr) := signals (noise_mem he)
def ensemble (he : ε ∈ Pr) := MET.graph v w id (labels he)
theorem bound (he : ε ∈ Pr) (i) : Chan (labels he i) 3 := by
  have hh := (local_block (Erasure.bec (pack (noise_mem he) i).property)).toChan
  norm_num at hh
  exact hh

theorem inputs {d : ℕ} {L K : Fin d → Rate Bool} {c : Fin d → ℝ}
    (l : ∀ i, Chan (L i) 3) (r : ∀ i, Chan (K i) 3)
    (h : ∀ i, Increment (L i) (K i) (c i)) :
    Increment (testRow L) (testRow K) (∑ i, c i) :=
  Increment.stack (by norm_num : (1:ℝ) ≤ 3) (fun i => (l i).lift_map
    (fun z : Config Bool d => z i)) (fun i => (r i).lift_map (fun z : Config Bool d => z i))
    (fun i => (h i).pullback (l i) (r i) (fun z : Config Bool d => z i))

theorem single_copy (he : ε ∈ Pr) (hd : δ ∈ Pr) (h : ε ≤ δ) :
    Increment (ensemble he).model.localObs (ensemble hd).model.localObs
      (4 * (δ - ε) * log 2) := by
  let c (a : Fin 5) := (noise δ a - noise ε a) * log 2
  have hu (a : Fin 5) : noise ε a ≤ noise δ a := by
    unfold noise
    split <;> first | exact h | exact le_rfl
  have hl (a) : Increment (labels he a) (labels hd a) (c a) :=
    single (u:=pack (noise_mem he) a) (v:=pack (noise_mem hd) a) (hu a)
  have hc : ∑ a, c a = 4 * (δ - ε) * log 2 := by
    have hc' (i) : c i = (δ-ε)*log 2 - (if i = 1 then (δ-ε)*log 2 else 0) := by
      by_cases hi : i = 1 <;> simp [c,noise,hi]
    simp only [hc',sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq',mem_univ,ite_true]
    push_cast
    ring
  rw [← hc]
  exact inputs (bound he) (bound hd) hl

theorem histories {d k m : ℕ} (a : Fin k → Fin d) (r : Fin k → Fin m)
    {L K : Fin d → Rate Bool} {c : ℝ} (hl : ∀ i, Chan (L i) 3)
    (hk : ∀ i, Chan (K i) 3) (hu : Increment (testRow L) (testRow K) c)
    (e : Design n (@id (Fin k))) :
    MET.givenCode a r id L e ≤ MET.givenCode a r id K e ∧
    MET.givenCode a r id K e ≤ MET.givenCode a r id L e + n * c := by
  have ha := testRow_chan (by norm_num : (1:ℝ) ≤ 3) hl
  have hb := testRow_chan (by norm_num : (1:ℝ) ≤ 3) hk
  let f := fun (i : Fin n) (z : Words n d) => z i
  have h := Increment.stack (one_le_pow₀ (n:=d) (show (1:ℝ) ≤ 3 by norm_num))
    (fun i => ha.lift_map (f i)) (fun i => hb.lift_map (f i)) (c:=fun _ => c)
    (fun i => hu.pullback ha hb (f i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h (lottery (MET.kernel_ne a r id L e))

theorem codeword (he : ε ∈ Pr) (hd : δ ∈ Pr) (h : ε ≤ δ) (e : Design n (@id Edge)) :
    MET.givenCode v w id (labels he) e ≤ MET.givenCode v w id (labels hd) e ∧
    MET.givenCode v w id (labels hd) e ≤ MET.givenCode v w id (labels he) e +
      n * (4 * (δ - ε) * log 2) := by
  exact histories v w (bound he) (bound hd) (single_copy he hd h) e

def actual (he : ε ∈ Pr) (n) := MET.codeEntropy v w id (labels he) n / log 2 * (5 / 4)

theorem per_bit (he : ε ∈ Pr) (hd : δ ∈ Pr) (h : ε ≤ δ) (hn : 0 < n) :
    actual he n ≤ actual hd n ∧ actual hd n ≤ actual he n + (δ - ε) := by
  let p := wireLaw n (@id Edge)
  let U := MET.givenCode v w id (labels he) (n:=n)
  let D := MET.givenCode v w id (labels hd) (n:=n)
  have ha : p.E U ≤ p.E D := p.mono fun e => (codeword he hd h e).1
  have hb : p.E D ≤ p.E U + n * (4 * (δ - ε) * log 2) := by
    refine le_trans (p.mono fun e => (codeword he hd h e).2) ?_
    rw [p.add,p.const]
  let f (z : ℝ) := z / n / (5:ℕ) / log 2 * (5 / 4)
  have hf : Monotone f := fun y z hy => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hy (by positivity)) (by positivity)) (by positivity)) (by positivity)
  exact ⟨hf ha,(hf hb).trans_eq (show f (p.E U + n * (4 * (δ - ε) * log 2)) =
    f (p.E U) + (δ - ε) by
      have hh : 0 < log 2 := by positivity
      have hp : (0:ℝ) < n := by positivity
      norm_num [f]
      field_simp)⟩


theorem ordered (he : ε ∈ Pr) (hd : δ ∈ Pr) (h : ε ≤ δ) :
    F ε ≤ F δ ∧ F δ ≤ F ε + 4*(δ-ε) := by
  have ha : Tendsto (actual he) atTop (𝓝 (F ε / 4)) := (formula he).2
  have hb : Tendsto (actual hd) atTop (𝓝 (F δ / 4)) := (formula hd).2
  have hc : ∀ᶠ n in atTop, actual he n ≤ actual hd n ∧ actual hd n ≤ actual he n + (δ-ε) :=
    (eventually_gt_atTop 0).mono fun _ hn => per_bit he hd h hn
  have h₁ := le_of_tendsto_of_tendsto ha hb (hc.mono fun _ hl => hl.1)
  have h₂ := le_of_tendsto_of_tendsto hb (ha.add_const (δ-ε)) (hc.mono fun _ hl => hl.2)
  constructor <;> linarith
end Codes.BEC.AR4JA

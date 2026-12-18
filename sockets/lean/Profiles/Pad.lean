module
public import Profiles.Need

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}
variable {d₀ : A → Slots T} {u : A → ℝ}

namespace Stock
variable (p : Stock d₀)

variable [DecidableEq T] [Fintype T]

abbrev Full (n : ℕ) := p.Copies n ⊕ Σ l, Fin (p.need n l)
def labels (n : ℕ) (g : T → A) : p.Full n → A :=
  Sum.elim (p.copy n) (fun z => g z.1)
def pad (n : ℕ) (g : T → A) := Stock.of d₀ (p.labels n g) (scale_pos n)

theorem padded (n) (g : T → A) (f : A → ℝ) :
    (p.pad n g).eval f = (p.core n).eval f + ∑ l, p.need n l / scale n * f (g l) := by
  rw [pad,of_eval,core,of_eval,Fintype.sum_sum_type,add_div]
  simp only [labels,Sum.elim_inl,Sum.elim_inr,add_right_inj]
  rw [Fintype.sum_sigma,Finset.sum_div]
  refine sum_congr rfl fun l _ => ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem quota_pad (n : ℕ) {g : T → A}
    (h : ∀ l, d₀ (g l) = ⟨1,fun _ => l⟩) (l : T) :
    (p.pad n g).quota l = budget n (p.quota l) := by
  rw [quota,padded]
  have hv (r : T) : (d₀ (g r)).qty l = if r = l then 1 else 0 := by
    rw [h]; by_cases hr : r = l <;> simp [Slots.qty,hr]
  simp only [hv,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    mem_univ,ite_true,need_eq,quota]
  ring

theorem balanced (n) {g : T → A} (h : ∀ l, d₀ (g l) = ⟨1,fun _ => l⟩) :
    loadBy (d₀ ∘ p.labels n g) = fun l => target n (p.quota l) := by
  funext l
  have he := p.quota_pad n h l
  rw [pad,of_quota,budget] at he
  exact_mod_cast (div_left_inj₀ (scale_pos n).ne').mp he

theorem pad_tendsto (g : ℕ → T → A) (h : ∀ n l, d₀ (g n l) = ⟨1,fun _ => l⟩) :
    Tendsto (fun n => p.pad n (g n)) atTop (𝓝 p) := by
  classical
  have hz (u : A → ℝ) (hu : ∀ n l, |u (g n l)| ≤ 2) :
      Tendsto (fun n => ∑ l, p.need n l / scale n * u (g n l)) atTop (𝓝 0) := by
    rw [← sum_const_zero (s := (univ : Finset T)) (M := ℝ)]
    refine tendsto_finsetSum _ fun i _ => ?_
    have he := p.need_conv i
    have hl := he.mul_const (2:ℝ)
    rw [zero_mul] at hl
    have hw (n) : |(p.need n i:ℝ)/scale n * u (g n i)| ≤ (p.need n i:ℝ)/scale n * 2 := by
      have hp := scale_pos n
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.need n i:ℝ)/scale n)]
      exact mul_le_mul_of_nonneg_left (hu n i) (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using hl.neg) hl
      (fun n => (abs_le.mp (hw n)).1) (fun n => (abs_le.mp (hw n)).2)
  apply p.tendsto
  · intro a
    let u : A → ℝ := fun i => if i = a then 1 else 0
    have hh (p : Stock d₀) : p.eval u = p.wt a := by simp [u,eval,mul_ite]
    simp_rw [← hh,padded,hh]
    have hi := hz u (by intros;unfold u;split <;> norm_num)
    simpa only [add_zero,Function.comp_def] using
      (((wt_ct a).continuousAt.tendsto.comp p.core_conv).add hi)
  · have hi := hz (fun i => (d₀ i).size) (by intro n l;rw [h];norm_num [Slots.size])
    simp_rw [total,padded]
    simpa only [add_zero,Function.comp_def,total] using
      ((total_ct.continuousAt.tendsto.comp p.core_conv).add hi)

end Stock

end
end Profiles


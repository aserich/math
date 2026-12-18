module
public import Profiles.Pad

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

variable [DecidableEq T]
def sliceList (n : ℕ) : Finset (Pins d₀) := (p.keep n).sigma fun _ => univ

def share (n : ℕ) (l : T) (i : Pins d₀) :=
  if colors d₀ i = l then (p.core n).wt i.1 / budget n (p.quota l) else 0

def loss (n : ℕ) (l : T) := (p.need n l / scale n) / budget n (p.quota l)

theorem share_le (n) (l : T) (h : 0 < p.quota l) (i) :
    p.share n l i ∈ Set.Icc (0:ℝ) (p.pick l i) := by
  unfold share pick
  split
  · exact ⟨div_nonneg ((p.core n).nn _) (h.trans (above n _)).le,
      div_le_div₀ (p.nn _) (p.core_le n _) h (above _ _).le⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem retained (n) (l : T) (F : Pins d₀ → ℝ) :
    (∑ i ∈ p.sliceList n, p.share n l i * F i) =
      (p.core n).eval (fun x => ∑ j, if (d₀ x).tag j = l then F ⟨x,j⟩ else 0) /
        budget n (p.quota l) := by
  rw [sliceList,Finset.sum_sigma,core,of_eval,p.copy_sum n (fun x => ∑ j, if (d₀ x).tag j = l then F ⟨x,j⟩ else 0),Finset.sum_div,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [share,colors,core_wt,ratio,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : (d₀ i).tag j = l <;> simp [hj]
  ring

theorem loss_eq (n) (l : T) :
    p.loss n l = 1 - ∑ i ∈ p.sliceList n, p.share n l i := by
  have he := p.retained n l (fun _ => 1)
  simp only [mul_one] at he
  rw [loss,need_eq,sub_div,div_self (p.quota_nn l |>.trans_lt (above n _)).ne',he]
  rfl

theorem loss_pos (n) (l : T) : 0 < p.loss n l :=
  div_pos (div_pos (by exact_mod_cast Nat.sub_pos_of_lt (p.fits n l)) (scale_pos _))
    ((p.quota_nn l).trans_lt (above n _))

variable [Fintype T]

theorem padded_average (n) (l : T) {g : T → A}
    (h : ∀ l, d₀ (g l) = ⟨1,fun _ => l⟩)
    (F : Pins d₀ → ℝ) (c : T → ℝ) (hc : ∀ t i, F ⟨g t,i⟩ = c t) :
    (p.pad n g).eval (fun x => ∑ j, if (d₀ x).tag j = l then F ⟨x,j⟩ else 0) /
      (p.pad n g).quota l =
      p.loss n l * c l + ∑ i ∈ p.sliceList n, p.share n l i * F i := by
  rw [p.quota_pad n h,padded,retained]
  have hev (t : T) :
      (∑ j, if (d₀ (g t)).tag j = l then F ⟨g t,j⟩ else 0) =
        if t = l then c t else 0 := by
    simp_rw [hc]
    rw [h];by_cases he : t = l <;> simp [he]
  simp only [hev,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true,loss]
  ring

end Stock

end
end Profiles


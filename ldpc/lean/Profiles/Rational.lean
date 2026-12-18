module
public import Profiles.Price

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]
variable [DecidableEq T] [Nonempty Q]

namespace Population
variable (P : Population T Q b)
def below (x : T → Trial Q) := ∀ l, Below (P.update x l) (x l)

def optimum (x : T → Trial Q) :=
  P.update x = x ∧ ∀ y, P.update y = y → P.score y ≤ P.score x

def value (q : Quantity) (x : T → Trial Q) :=
  match q with
  | .divergence => P.score x
  | .information => P.conditional - P.score x

end Population

namespace Packet
variable (B : Packet T Q b)
variable {s : ℝ} (hb : 1 ≤ b) (ht : B.active) (h : 0 < s) (x : T → Trial Q)

omit [Nonempty Q] in
theorem active.onto {F : Packet T Q b} (g : F.active) : Function.Surjective F.t := by
  intro l
  by_contra hn
  exact (g l).ne' (count_zero _ hn)

theorem lift_solution {μ : Fin B.k → Trial Q} (hm : B.P.step 1 μ = μ) :
    ∃ x, μ = x ∘ B.t ∧ (B.pop hb ht h).update x = x := by
  choose i hi using ht.onto
  let x := μ ∘ i
  have he : μ = x ∘ B.t := funext fun j => (congrFun hm j).symm.trans
    ((B.P.step_equal 1 μ (hi (B.t j)).symm).trans (congrFun hm _))
  refine ⟨x,he,?_⟩
  have hu : B.P.step 1 (x ∘ B.t) = x ∘ B.t := by rw [← he]; exact hm
  funext l
  obtain ⟨j,rfl⟩ := ht.onto l
  exact (B.step hb ht h x j).symm.trans (congrFun hu j)

theorem universal {v : ℝ} (g : Maximum B.P.model (stage Q B.k 1) v)
    (hx : (B.pop hb ht h).below x) :
    (B.pop hb ht h).score x ≤ v / s := by
  let l := (B.good hb).ready
  have ht1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  rw [← B.score_eq hb ht h x,← (B.good hb).objective ht1]
  refine div_le_div_of_nonneg_right (g.comparable l.sound (stage_allowed Q B.k l.ge ht1)
    (Or.inr ?_)) h.le
  intro j
  rw [(B.good hb).recursion ht1,B.step hb ht h]
  exact hx _

theorem limits :
    ∃ x : T → Trial Q, (B.pop hb ht h).update x = x ∧
      (∀ y, (B.pop hb ht h).below y →
        (B.pop hb ht h).score y ≤ (B.pop hb ht h).score x) ∧
      ∀ q, Tendsto (fun n => B.cost q n / n / s) atTop
        (𝓝 ((B.pop hb ht h).value q x)) := by
  let l := (B.good hb).ready
  have ht1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨c,hc⟩ := l.sound.maximum (stage_allowed Q B.k l.ge ht1)
  have he := l.limit hc
  have hu := l.mutualInfo_limit hc
  have hl (y) := B.universal hb ht h y hc
  obtain ⟨μ,hm,hj,_⟩ := hc
  rw [(B.good hb).recursion ht1] at hm
  obtain ⟨x,rfl,hx⟩ := B.lift_solution hb ht h hm
  rw [(B.good hb).objective ht1] at hj
  have hp : (B.pop hb ht h).score x = c/s := (B.score_eq hb ht h x).symm.trans
    (congrArg (· / s) hj)
  refine ⟨x,hx,fun y hy => (hl y hy).trans_eq hp.symm,?_⟩
  intro q
  cases q with
  | divergence =>
    simp_rw [Population.value,hp,B.divergence]
    exact he.div_const _
  | information =>
    simp_rw [Population.value,hp,B.mutual_eq hb,← B.price hb ht h,← sub_div]
    exact hu.div_const _

end Packet

end
end Profiles


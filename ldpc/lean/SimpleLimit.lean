import Conditional
import Positive
import OnePool.Statement
open Selection Sockets Finset Filter Real Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {Y : Type} {n k : ℕ} {tag : Fin k → Y}


open OnePool
variable {Q S : Type} [Fintype Q] [Fintype S] {d m : ℕ} {a b c : ℝ}
    {M : Model S Q k} {P : Profile Q Y d m k}

def onWire (M : Model S Q k) (e : Design n tag) :=
  remaining (iid M.prior n) (network M (Sockets.full Q k n) e)

omit [Fintype Q] in
theorem swap_bound [DecidableEq Y] (r : Ready M tag b) (n : ℕ) :
    SwapBound (onWire (n:=n) (tag:=tag) M) (2 * (8*roof k b)) := by
  intro e z x y h
  have l := legal_full (Q:=Q) (n:=n) (k:=k) r.ge
  exact Compare.entropy_close (r.net l _).toChan (r.net l _).toChan _
    (fun p => (r.net_swap l e z h).gain (r.net l _) (r.net l _) p)

def average {I : Type} (A : Finset I) (f : I → ℝ) := (∑ e ∈ A, f e)/A.card

theorem batch [Nonempty Q] [Nonempty S] [DecidableEq Y] (r : Ready M tag b) (h : Maximum M (stage Q k 1) c)
    (v : Fin k → Fin d) (w : Fin k → Fin m) :
    Tendsto (fun n => average (simple tag v w n) (onWire M) / n) atTop
      (𝓝 (entropy M.prior - Compare.expense M + c)) :=
  transfer (exp_pos _) _ (eventually_positive tag v w) _ (swap_bound r) (Compare.finite_residual r h)

theorem profile [Nonempty Q] [DecidableEq Y] (r : P.Good b) (h : Maximum P.model (stage Q k 1) c) :
    Tendsto (fun n => average (simple P.tag P.home P.check n) (onWire P.model) / n / d)
      atTop (𝓝 ((entropy P.model.prior - Compare.expense P.model + c)/d)) :=
  (batch r.ready h P.home P.check).div_const _

variable {B : Profile Bool Unit d m k}
theorem at_code (r : Binary B b) (e : Design n B.tag) :
    onWire B.model e = givenWiring B e := by
  unfold onWire remaining
  rw [(r.good.ready.net (legal_full r.good.ready.ge) e).out_test _ entropy_ct]
  exact transport r e

theorem code_limit (r : Binary B b) (hl : Tendsto (codeEntropy B) atTop (𝓝 a)) :
    Tendsto (fun n => average (simple B.tag B.home B.check n) (givenWiring B) / n / d)
      atTop (𝓝 a) := by
  obtain ⟨z,hz⟩ := r.good.ready.sound.maximum
    (stage_allowed Bool k r.good.ready.ge ⟨zero_le_one,le_rfl⟩)
  have he (n : ℕ) : onWire (n:=n) (tag:=B.tag) B.model = givenWiring B :=
    funext (at_code r)
  have hs := (Compare.finite_residual r.good.ready hz).div_const (d:ℝ)
  have hh := profile r.good hz
  change Tendsto (fun n => (wireLaw n B.tag).E (onWire B.model) / n / d) _ _ at hs
  simp only [he] at hs hh
  exact tendsto_nhds_unique hl hs ▸ hh
end Codes.Simple

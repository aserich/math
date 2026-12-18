module
public import OnePool.CheckKernel

/-! A bit-node law and a check *edge* law. Labels of types are arbitrary
finite types and their probabilities need not be rational. A check of
excess j has degree j+1. Isolated checks contribute zero to entropy. -/
@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

structure Scheme (A R : Type) [Fintype A] [Fintype R] where
  α : Selection.Dist A
  ρ : Selection.Dist R
  v : A → ℕ
  j : R → ℕ
  pos : 0 < α.E (fun a => (v a:ℝ))

namespace Scheme
variable {A R : Type} [Fintype A] [Fintype R]
variable (P : Scheme A R) (L : A → Rate Bool)

def mean := P.α.E fun a => (P.v a:ℝ)
theorem mean_pos : 0 < P.mean := P.pos

def edge : Selection.Dist A :=
  ⟨fun a => P.α a * P.v a / P.mean,fun a => div_nonneg
    (mul_nonneg (P.α.nn a) (by positivity)) P.mean_pos.le,
    by rw [← sum_div]; exact div_self P.mean_pos.ne'⟩

theorem size_biased (f : A → ℝ) :
    P.mean * P.edge.E f = P.α.E (fun a => P.v a * f a) := by
  rw [Selection.Dist.E,Selection.Dist.E,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change P.mean * ((P.α a * P.v a / P.mean) * f a) = _
  rw [← mul_assoc, mul_div_cancel₀ _ P.mean_pos.ne']
  ring

def feed (x : Belief) := pick P.ρ (fun r => send (P.j r) x)

def root (x : Belief) (a : A) := L a ⋆ₛ copies (P.feed x) (P.v a)
def openSite (x : Belief) (a : A) := L a ⋆ₛ copies (P.feed x) (P.v a-1)
def B (x : Belief) := lawSum fair P.edge (fun a => out fair (P.openSite L x a))
def sites (x : Belief) := P.α.E (fun a => remaining fair (P.root L x a))
def adjust (x : Belief) := P.mean * P.ρ.E (fun r =>
  correction x (P.j r + 1) / (P.j r + 1:ℝ))
def bethe (x : Belief) := P.sites L x + P.adjust x
def energy (x : Belief) := P.α.E (fun a => gain (P.root L x a) fair)
def tax (x : Belief) := P.mean * P.ρ.E (fun r =>
  P.j r / (P.j r + 1:ℝ) * checkCost (P.j r+1) x)
def J (x : Belief) := P.energy L x - P.tax x
def offset := P.α.E (fun a => entropy fair - known fair (L a)) -
  P.mean * P.ρ.E (fun r => log 2 / (P.j r + 1:ℝ))

theorem feed_chan (x : Belief) : Chan (P.feed x) 2 :=
  pick_channel _ (by norm_num) fun _ => send_chan _ _

theorem feed_symm (x : Belief) : Invariant complement (P.feed x) := by
  intro f
  exact P.ρ.eq fun _ => send_symm _ _ f

theorem feed_var : Varies P.feed := by
  intro Z _ a f ha hf
  exact Selection.Dist.continuous_E continuous_const fun r => send_var (P.j r) ha hf

theorem feed_known (x : Belief) :
    known fair (P.feed x) = P.ρ.E fun r => checkCost (P.j r) x := by
  rw [feed,known_pick]
  exact P.ρ.eq fun _ => send_known _ _ _

theorem feed_gain (x p : Belief) :
    av p (gain (P.feed x)) = P.ρ.E fun r => kernel (P.j r) x p :=
  gain_pick _ (fun r => send_chan (P.j r) x) _

theorem repeats (x : Belief) (j : ℕ) : Chan (copies (P.feed x) j) (2^j) :=
  stack_chan (by norm_num) fun _ => P.feed_chan x

theorem feeds_var (j : ℕ) : Varies fun x => copies (P.feed x) j :=
  stack_var (G:=fun x (_ : Fin j) => P.feed x) fun _ => P.feed_var

theorem node_chan (hL : ∀ a, Chan (L a) 2) (x : Belief) (a : A) :
    Chan (P.root L x a) (2 * 2^P.v a) := (hL a).both (P.repeats x _)

theorem node_var (hL : ∀ a, Chan (L a) 2) (a : A) :
    Varies fun x => P.root L x a :=
  both_var (G:=fun _ => L a) (H:=fun x => copies (P.feed x) (P.v a))
    (hL a).fixed (P.feeds_var _)

theorem B_ct (hL : ∀ a, Chan (L a) 2) : Continuous (P.B L) := by
  apply lawSum_ct
  intro a
  exact varying_out (G:=fun x => P.openSite L x a)
    (both_var (G:=fun _ => L a) (H:=fun x => copies (P.feed x) (P.v a-1))
      (hL a).fixed (P.feeds_var _))
    (fun x => (hL a).both (P.repeats x _)) continuous_const

theorem B_symm (hL : ∀ a, Chan (L a) 2)
    (hs : ∀ a, Invariant complement (L a)) (x : Belief) : SymmetricLaw (P.B L x) := by
  intro f hf
  rw [B,lawSum_av _ _ _ (hf.comp (permute_ct _)),lawSum_av _ _ _ hf]
  refine P.edge.eq fun a => ?_
  exact symmetric_output ((hL a).both (P.repeats x (P.v a-1)))
    ((hs a).both (stack_invariant (fun _ => P.feed_symm x))) f hf

theorem variation (hL : ∀ a, Chan (L a) 2) (x : Belief) :
    P.bethe L x = P.offset L + P.J L x := by
  have he (a) : remaining fair (P.root L x a) =
      (entropy fair - known fair (L a)) - P.v a * known fair (P.feed x)
        + gain (P.root L x a) fair := by
    rw [(P.node_chan L hL x a).site_entropy,root,known_both (hL _) (P.repeats _ _),
      copies,known_stack (by norm_num : (1:ℝ) ≤ 2) (fun _ => P.feed_chan x)]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have ha : P.adjust x = P.mean * P.ρ.E (fun r =>
      checkCost (P.j r) x - log 2 / (P.j r + 1:ℝ) -
        P.j r / (P.j r + 1:ℝ) * checkCost (P.j r+1) x) := by
    apply congrArg (P.mean * ·)
    refine P.ρ.eq fun r => ?_
    simp only [OnePool.correction,parityEntropy,checkCost,Nat.cast_succ]
    rw [Nat.add_sub_cancel]
    field_simp
    ring
  rw [bethe,sites,ha,J,energy,offset,tax]
  simp only [he,Selection.Dist.add,Selection.Dist.sub,Selection.Dist.right,P.feed_known]
  unfold mean
  ring

theorem J_ct (hL : ∀ a, Chan (L a) 2) : Continuous (P.J L) := by
  refine Continuous.sub (Selection.Dist.continuous_E continuous_const (fun a =>
    varying_gain (G:=fun x => P.root L x a) (P.node_var L hL a) continuous_const))
    (continuous_const.mul (Selection.Dist.continuous_E continuous_const fun r =>
      continuous_const.mul (cost_ct _)))

theorem bethe_ct (hL : ∀ a, Chan (L a) 2) : Continuous (P.bethe L) := by
  simp_rw [funext (P.variation L hL)]
  exact continuous_const.add (P.J_ct L hL)
end Scheme
end Codes.Density

module

public import Capacity.Decision
public import Capacity.Universal

/-! A decision can see only the locations used by its two arithmetic
expressions. Change of measure on those locations avoids any loss that
is exponential in the physical blocklength. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

def Reads {I Y V : Type} (s : Finset I) (f : (I → Y) → V) :=
  ∀ u v,(∀ i ∈ s,u i = v i) → f u = f v

namespace Reads
variable {I Y U V W : Type} [DecidableEq I] {s r : Finset I}
    {f : (I → Y) → U} {g : (I → Y) → V}

theorem pair (hf : Reads s f) (hg : Reads r g) (op : U → V → W) :
    Reads (s ∪ r) (fun u ↦ op (f u) (g u)) := by
  intro u v h
  exact congrArg₂ op (hf u v fun i hi ↦ h i (mem_union_left _ hi))
    (hg u v fun i hi ↦ h i (mem_union_right _ hi))

variable [Fintype I] [Fintype Y]

private theorem restricted (a : I → Prop) [DecidablePred a] (p q : I → FD Y)
    {h : ℕ} (hh : 0 < h) (hs : Fintype.card {i // a i} ≤ h)
    (hu : ∀ i y,share h*p i y ≤ q i y)
    (f : (I → Y) → ℝ) (hf : ∀ y,0 ≤ f y) (ha : ∀ u v,(∀ i,a i → u i = v i) → f u = f v) :
    (FD.pi p).E f ≤ exp 1 * (FD.pi q).E f := by
  let d := fun i ↦ (p i).exists_pos.choose
  let extend := fun x : {i // a i} → Y ↦ fun i ↦ if hi : a i then x ⟨i,hi⟩ else d i
  let g := fun x ↦ f (extend x)
  have he (v : I → FD Y) : (FD.pi v).E f = (FD.pi fun i : {i // a i} ↦ v i).E g := by
    refine Eq.trans ?_ (congrArg (fun u ↦ u.E g) (FD.pi_restrict v a))
    rw [FD.map_E]
    apply FD.agree
    intro x
    exact ha _ _ fun i hi ↦ by simp [extend,hi]
  rw [he p,he q]
  exact FD.product_transfer _ _ hh hs (fun i ↦ hu i) g (fun _ ↦ hf _)

theorem transfer (p q : I → FD Y) {h : ℕ} (hh : 0 < h) (hs : s.card ≤ h)
    (hu : ∀ i y,share h*p i y ≤ q i y)
    (f : (I → Y) → ℝ) (hf : ∀ y,0 ≤ f y) (ha : Reads s f) :
    (FD.pi p).E f ≤ exp 1 * (FD.pi q).E f := by
  apply restricted (· ∈ s) p q hh _ hu f hf ha
  simpa only [Fintype.card_subtype,filter_mem_eq_inter,univ_inter] using hs
end Reads

theorem Formula.locality {I Y : Type} [DecidableEq I]
    {src : Set ((I → Y) → ℕ)} {f : (I → Y) → ℕ} {n : ℕ} (a : Formula src n f)
    (h : ∀ g ∈ src,∃ i : I,Reads {i} g) :
    ∃ s : Finset I, s.card ≤ n ∧ Reads s f := by
  induction a with
  | const _ _ => exact ⟨∅,by simp,fun _ _ _ ↦ rfl⟩
  | input hh =>
    obtain ⟨i,hi⟩ := h _ hh
    exact ⟨{i},by simp,hi⟩
  | add _ _ u v =>
    obtain ⟨s,hs,hh⟩ := u
    obtain ⟨r,hr,ht⟩ := v
    exact ⟨s ∪ r,(card_union_le _ _).trans (Nat.add_le_add hs hr),hh.pair ht (·+·)⟩
  | mul _ _ u v =>
    obtain ⟨s,hs,hh⟩ := u
    obtain ⟨r,hr,ht⟩ := v
    exact ⟨s ∪ r,(card_union_le _ _).trans (Nat.add_le_add hs hr),hh.pair ht (·*·)⟩
  | more _ hn ih =>
    obtain ⟨s,hs,hh⟩ := ih
    exact ⟨s,hs.trans hn,hh⟩

namespace Net.Code

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Net ι} {M : ι → ℕ}
    (C : N.Code M) (Q : Ch N.P.Visible)

theorem locality (r : N.Grid) (t : ℕ) (i : ι) (k : Fin (M i)) :
    ∃ s : Finset N.Loc, s.card ≤ 2*N.P.growth^t ∧
      Reads s (fun y ↦ C.matched Q r t y i k) := by
  let L := fun (y : N.Loc → Q.Y) ↦ N.entries r (fun l ↦ Q.quant N.P.resolution (y l))
  let src : Set ((N.Loc → Q.Y) → ℕ) := {w | ∃ l v,w = fun u ↦ L u l v}
  have hw (g) (hg : g ∈ src) : ∃ l : N.Loc,Reads {l} g := by
    obtain ⟨l,v,rfl⟩ := hg
    refine ⟨l,fun x y h ↦ ?_⟩
    simp only [L,entries,h l (mem_singleton_self _)]
  have hl (l : N.Loc) (v : N.P.Visible) : Formula src 1 (fun u ↦ L u l v) :=
    Formula.input ⟨l,v,rfl⟩
  have ha := N.posterior_cost src C.K (N.syndrome C.K C.d) (N.pin C.d) C.side L hl t
  let j := (C.gen i).read k
  obtain ⟨s,hs,h1⟩ := (N.chosen_cost src ha i j 0).locality hw
  obtain ⟨v,hv,h2⟩ := (N.chosen_cost src ha i j 1).locality hw
  rw [two_mul]
  refine ⟨s ∪ v,(card_union_le _ _).trans (Nat.add_le_add hs hv),fun x y h ↦ ?_⟩
  change C.matched Q r t x i k = C.matched Q r t y i k
  simp only [matched,C.integer_receiver]
  let e (u) := N.posterior id C.side C.K (N.syndrome C.K C.d) (N.pin C.d) (L u) t
  change N.select (N.natDecide (e x)-C.d) i j = N.select (N.natDecide (e y)-C.d) i j
  rw [N.select_decide,N.select_decide]
  exact (h1.pair h2 fun a b ↦ (if a < b then (1:B₂) else 0)-N.select C.d i j) x y h

end Net.Code
end
end Capacity


module
public import Bethe.Payoff

@[expose] public section
namespace Bethe.Actions
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {c W ε : ℝ} {d k r n : ℕ} {Q : Palette} (A : Actions c)
  {v : T.V} {u : S.V}


/-- One nearest-neighbour round per time step. -/
def regret (T : Tree) : ℕ → T.V → A.X → ℝ
  | 0 => fun _ _ => 0
  | n+1 => fun v => Regret.update (regret T n v)
      (A.payoff T (fun w => Regret.play (regret T n w)) v)

def mix (T : Tree) (n : ℕ) (v : T.V) := Regret.play (A.regret T n v)
def earn (T : Tree) (n : ℕ) (v : T.V) := (A.mix T n v).E (A.payoff T (A.mix T n) v)
def avg (T : Tree) (N : ℕ) := (∑ n ∈ range N, ∫ v, A.earn T n v ∂T.μ) / (N:ℝ)

theorem regret_match (he : T.Exact Q) (he' : S.Exact Q)
    (h : T.code Q.toPaint n v = S.code Q.toPaint n u) :
    A.regret T n v = A.regret S n u := by
  induction n generalizing v u with
  | zero => simp only [regret]
  | succ n ih =>
    have H := A.payoff_match (r:=n) (p:=A.mix T n) (q:=A.mix S n) he he'
      (fun v u hh => congrArg Regret.play (ih hh)) h
    exact congrArg₂ Regret.update (ih (Tree.code_step.mp h).1) H

theorem mix_match (he : T.Exact Q) (he' : S.Exact Q)
    (h : T.code Q.toPaint n v = S.code Q.toPaint n u) :
    A.mix T n v = A.mix S n u := congrArg Regret.play (A.regret_match he he' h)

theorem mix_known (he : T.Exact Q) (n : ℕ) : T.Known Q.toPaint n (A.mix T n) :=
  fun _ _ h => A.mix_match he he h

theorem earn_match (he : T.Exact Q) (he' : S.Exact Q)
    (h : T.code Q.toPaint (n+1) v = S.code Q.toPaint (n+1) u) :
    A.earn T n v = A.earn S n u := by
  unfold earn
  rw [A.mix_match he he' (Tree.code_step.mp h).1,
      A.payoff_match he he' (fun _ _ hh => A.mix_match he he' hh) h]

theorem earn_abs (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (n : ℕ) (v : T.V) :
    |A.earn T n v| ≤ A.bound d W := (A.mix T n v).abs_bound (A.payoff_abs hc hW hd _ _)

theorem earn_int (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) (n : ℕ) : Integrable (A.earn T n) T.μ :=
  int_bound (Tree.Known.m (T:=T) (P:=Q.toPaint) (r:=n+1) (fun _ _ h => A.earn_match he he h))
    (A.earn_abs hc hW hd n)

theorem sum_bound (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    {N : ℕ} (hN : 0 < N) (hε : 0 < ε)
    (h : (Fintype.card A.X:ℝ) * (2*A.bound d W)^2 ≤ N*ε^2) (v : T.V) (a : A.X) :
    ∑ n ∈ range N, A.payoff T (A.mix T n) v a ≤ (∑ n ∈ range N, A.earn T n v) + N*ε :=
  Regret.bound (fun n => A.regret T n v) (fun n => A.payoff T (A.mix T n) v)
    (fun _ => rfl) (fun _ => rfl) (fun _ => A.payoff_abs hc hW hd _ v) hN hε h a

theorem value_avg (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) {N : ℕ} (hN : 0 < N) (hε : 0 < ε)
    (h : (Fintype.card A.X:ℝ) * (2*A.bound d W)^2 ≤ N*ε^2)
    {x : T.V → A.X} (hx : Measurable x) :
    T.value c (A.label ∘ x) ≤ A.avg T N + ε := by
  have hy (n : ℕ) (_ : n ∈ range N) := A.payoff_int hc hW hd he (A.mix_known he n) hx
  have hr (n : ℕ) (_ : n ∈ range N) := A.earn_int hc hW hd he n
  have hs := integral_mono (integrable_finsetSum _ hy)
    ((integrable_finsetSum _ hr).add (integrable_const ((N:ℝ)*ε)))
    (fun v => A.sum_bound hc hW hd hN hε h v (x v))
  simp only [Pi.add_apply] at hs
  rw [integral_add (integrable_finsetSum _ hr) (integrable_const _), integral_finsetSum _ hy,
      integral_finsetSum _ hr,integral_const,probReal_univ,one_smul] at hs
  have H := (sum_le_sum (s:=range N) (fun n _ => A.payoff_bound hc hW hd he (A.mix_known he n) hx)).trans hs
  rw [sum_const,card_range,nsmul_eq_mul] at H
  unfold avg
  rw [← sub_le_iff_le_add, le_div_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)]
  nlinarith only [H]
theorem draw_grid (hd : T.Cap d) {p : T.V → Dist A.X} (hp : T.Known Q.toPaint r p) :
    ∃ g : Grid, ∀ v a, (p v).tail a ∈ g.pts := by
  let s := (hp.finite hd).toFinset
  refine ⟨Grid.Of ((s ×ˢ univ).image (fun k : Dist A.X × A.X => k.1.tail k.2)), fun v a =>
    Grid.mem_Of (mem_image.mpr ⟨(p v,a),mem_product.mpr ⟨?_,mem_univ _⟩,rfl⟩) ((p v).tail_bounds a)⟩
  exact (hp.finite hd).mem_toFinset.mpr (Set.mem_range_self v)

theorem earn_le (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) (n : ℕ) {L : ℝ}
    (h : ∀ x : T.V → A.X, T.Known Q.toPaint n x → T.value c (A.label ∘ x) ≤ L) :
    (∫ v, A.earn T n v ∂T.μ) ≤ L := by
  have hp := A.mix_known he n
  obtain ⟨g,hg⟩ := A.draw_grid (Q:=Q) hd hp
  let f (i : g.X) (v : T.V) := A.payoff T (A.mix T n) v (A.draw T (A.mix T n) i.val v)
  have hm (i : g.X) := A.draw_m (Q:=Q) hp i.val
  have hh (v : T.V) : A.earn T n v = ∑ i, g.law i * f i v := by
    have hh := Dist.image_E g.law (fun i => (A.mix T n v).draw i.val)
      (A.payoff T (A.mix T n) v)
    rw [(A.mix T n v).draw_law g (hg v)] at hh
    exact hh
  rw [funext hh,integral_finsetSum _ (fun i _ =>
    (A.payoff_int hc hW hd he hp (hm i)).const_mul (g.law i))]
  refine le_trans ?_ (g.law.const L).le
  refine sum_le_sum (fun i _ => ?_)
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (g.law.nn i)
  change (∫ v, A.payoff T (A.mix T n) v (A.draw T (A.mix T n) i.val v) ∂T.μ) ≤ L
  rw [← A.payoff_sharp hc hW hd he hp (g.bound _ i.property).2]
  exact h _ (fun v u e => by rw [draw,draw,hp _ _ e])

theorem avg_le (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) {N : ℕ} (hN : 0 < N) {L : ℝ}
    (h : ∀ x : T.V → A.X, T.Known Q.toPaint N x → T.value c (A.label ∘ x) ≤ L) :
    A.avg T N ≤ L := by
  refine (div_le_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).mpr ?_
  have H := sum_le_sum (s:=range N) fun n hn =>
    A.earn_le hc hW hd he n (L:=L) (fun x hx => h x
      (fun v u e => hx _ _ (Tree.code_mono e (mem_range.mp hn).le)))
  rwa [sum_const,card_range,nsmul_eq_mul,mul_comm] at H

theorem avg_best (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) {N : ℕ} (hN : 0 < N) : A.avg T N ≤ T.best c :=
  A.avg_le hc hW hd he hN fun _ hx => (A.label_trial hx.m).le hc hW hd.finite

theorem avg_local (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) {N : ℕ} (hN : 0 < N) {L : ℝ} (h : L < A.avg T N) :
    ∃ x : T.V → A.X, T.Known Q.toPaint N x ∧ L < T.value c (A.label ∘ x) := by
  by_contra! h'
  exact h.not_ge (A.avg_le hc hW hd he hN h')

end
end Bethe.Actions

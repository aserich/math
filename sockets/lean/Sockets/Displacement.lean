module
public import Sockets.Watch

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

theorem diff_le_two {X : Type} [Fintype X] (p q : Dist X) : diff p q ≤ 2 := by
  refine (sum_le_sum (s := univ) (f := fun i => |p i - q i|) (g := fun i => p i + q i)
    fun i _ => (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (p.nn _),abs_of_nonneg (q.nn _)])).trans_eq ?_
  rw [sum_add_distrib,p.one,q.one,one_add_one_eq_two]

theorem off_list {X I : Type} [Fintype X] [Fintype I] (p : Dist X)
    (s : I → X) {a b C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hp : ∀ i, p (s i) ≤ b) {f : X → ℝ} (hf : ∀ x, f x ≤ C)
    (h : ∀ x, p x ≠ 0 → (∀ i, x ≠ s i) → f x ≤ a) :
    p.E f ≤ a + C * (Fintype.card I*b) := by
  classical
  let hit (x : X) (i : I) := if x = s i then (1:ℝ) else 0
  have hn (x i) : 0 ≤ hit x i := by unfold hit;split <;> norm_num
  have he (x) (hx : p x ≠ 0) : f x ≤ a + C * ∑ i, hit x i := by
    by_cases hn' : ∀ i, x ≠ s i
    · exact (h x hx hn').trans (le_add_of_nonneg_right
        (mul_nonneg hc (sum_nonneg fun _ _ => hn _ _)))
    push Not at hn'
    obtain ⟨i,hi⟩ := hn'
    have hz : (1:ℝ) ≤ ∑ j, hit x j :=
      (show (1:ℝ) = hit x i from (ite_eq_left hi).symm).trans_le
        (single_le_sum (fun j _ => hn x j) (mem_univ i))
    exact (hf x).trans ((le_mul_of_one_le_right hc hz).trans (le_add_of_nonneg_left ha))
  refine (supported_le p he).trans ?_
  rw [p.add,p.const,p.left,p.sum univ hit]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc)
  have hh (i) : p.E (fun x => hit x i) = p (s i) := by simp [Dist.E,hit,mul_ite]
  simp only [hh]
  exact (sum_le_sum fun i _ => hp i).trans_eq (by simp)

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Trial (Config S n)}
  {J : Type} [Fintype J] [DecidableEq J] {T : I → Dist (Wire n k)}
variable [DecidableEq Y] {hA : (free A).Nonempty} {s : I → Wire n k}

variable [Fintype Q] [Nonempty S] {h η : ℝ} {μ ν : Fin k → Trial Q} {w : I → Wire n k}
  {G : Rate (S × (I → Q))} {f : (Fin k → Trial Q) → Dist (I → Q) → ℝ}
  {U : (Fin k → Trial Q) → Dist S → ℝ}

variable [NeZero n] [NeZero N] {q' : Dist (Config S (n+1))} {x : Wire n k}

def moves (M : Model S Q k) (hA : (free A).Nonempty) (z : Record S n tag) (i : Fin k) :=
  (target tag hA i).E fun x => movement M x z

def displacement (M : Model S Q k) (hA : (free A).Nonempty) (d : ℕ) (z : Record S n tag) :=
  (d:ℝ)*((free A).card:ℝ)⁻¹ + ∑ i, moves M hA z i

omit [NeZero n] [Nonempty S] in
theorem moves_nn (M : Model S Q k) (hA : (free A).Nonempty) (z : Record S n tag) (i : Fin k) :
    0 ≤ moves M hA z i := (target tag hA i).nonneg fun _ => diff_nn _ _

theorem Ready.move_mean (l : Ready M tag b) (v : Legal A b) (hA : (free A).Nonempty)
    (g : Block G a) (hs : Function.Injective s) (hd : ∀ i, (s i).1 ∈ free A)
    (hδ : δ*n ≤ (free A).card) (he : 0 ≤ ε) (hf : Fits M tag n N b δ ε (shiftFee M.prior G))
    (i : Fin k) :
    traceLaw M tag A N s G (fun z => moves M hA z i) ≤
      ε + 2 * (Fintype.card I * ((free A).card:ℝ)⁻¹) := by
  have ht := l.trace_atomic v N s g
  unfold moves
  rw [ht.commute (target tag hA i) (fun z x => movement M x z)]
  refine off_list (target tag hA i) s he (by norm_num)
    (fun j => target_bound tag hA i (s j)) (fun x => ?_) (fun x hx hn =>
      l.move_bound v hA g hs hd hδ (target_in _ hx).1 hn hf)
  exact (ht.mono (g := fun _ => 2) fun _ => diff_le_two _ _).trans_eq (ht.const _)

theorem Ready.displacement_bound (l : Ready M tag b) (v : Legal A b) (hA : (free A).Nonempty)
    (g : Block G a) (hs : Function.Injective s) (hd : ∀ i, (s i).1 ∈ free A)
    (hδ : δ*n ≤ (free A).card) (he : 0 ≤ ε) (hf : Fits M tag n N b δ ε (shiftFee M.prior G))
    (d : ℕ) :
    traceLaw M tag A N s G (displacement M hA d) ≤
      (d + 2*(k:ℝ)*Fintype.card I) * ((free A).card:ℝ)⁻¹ + k*ε := by
  have ht := l.trace_atomic v N s g
  unfold displacement
  rw [ht.add,ht.const,ht.sum univ (moves M hA)]
  refine (add_le_add le_rfl (sum_le_sum (s := univ)
    fun i _ => l.move_mean v hA g hs hd hδ he hf i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end Sockets


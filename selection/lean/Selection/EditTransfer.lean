module
public import Selection.EditPosterior

/-! Coupled observations which determine each other given the signed edit list.
The list may depend arbitrarily on the latent state. -/
@[expose] public section
open Real Selection Finset Filter
noncomputable section
namespace Sparse.Edits
variable {Ω X Y S A : Type} [Fintype S] [Fintype A] [Nonempty A] {M : ℝ}
    {p : Ω → ℝ} {σ : Ω → S} {x : Ω → X} {y : Ω → Y}

def guess (f : Transcript A → Selection.Dist S) (s : S) :=
  ∑' l, code l * f l s

theorem guess_prob (f : Transcript A → Selection.Dist S) :
    (∀ s, 0 ≤ guess f s) ∧ (∑ s, guess f s) = 1 ∧
    ∀ l s, code l * f l s ≤ guess f s := by
  have hn (l : Transcript A) (s : S) := mul_nonneg (code_pos l).le ((f l).nn s)
  have hs (s : S) : Summable (fun l => code l * f l s) :=
    kraft.summable.of_nonneg_of_le (fun l => hn l s)
      (fun l => mul_le_of_le_one_right (code_pos l).le ((f l).le s))
  refine ⟨fun s => tsum_nonneg fun l => hn l s,?_,
    fun l s => (hs s).le_tsum l (fun i _ => hn i s)⟩
  rw [show (∑ s, guess f s) = ∑' l, ∑ s, code l * f l s from
    (Summable.tsum_finsetSum (f:=fun s l => code l * f l s) (fun s _ => hs s)).symm]
  simp_rw [← Finset.mul_sum,Selection.Dist.one,mul_one]
  exact kraft.tsum_eq

theorem coding (hn : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (Q : Observation p σ x) (R : Observation p σ y)
    (e : Ω → Transcript A) (hm : HasSum (fun i => p i * (e i).1) M)
    (decode : X → Transcript A → Y) (hd : ∀ i, 0 < p i → decode (x i) (e i) = y i) :
    Q.conditional ≤ R.conditional + budget A M := by
  let f := fun a l => R.post (decode a l)
  let t := fun a s => guess (f a) s / Q.post a s
  have ht (a s) : 0 ≤ t a s := div_nonneg ((guess_prob _).1 s) ((Q.post a).nn s)
  have hu (a) : (Q.post a).E (t a) ≤ 1 := by
    refine (sum_le_sum (g:=guess (f a)) ?_).trans_eq (guess_prob _).2.1
    intro s _
    by_cases hz : Q.post a s = 0
    · rw [hz,zero_mul]
      exact (guess_prob _).1 _
    exact (mul_div_cancel₀ _ hz).le
  obtain ⟨z,hz,h⟩ := Q.loss_bound hn t ht hu
  have hj := ((R.integrable hn).add (mean_cost e hp hm)).add (h.sub hp)
  refine (hasSum_le ?_ (Q.integrable hn) hj).trans (by linarith)
  intro i
  rcases (hn i).eq_or_lt with he|hi
  · rw [← he]; ring_nf; exact le_rfl
  have hq := Q.positive hn hi
  have hr := R.positive hn hi
  have hc := code_pos (e i)
  have hh : code (e i) * R.post (y i) (σ i) ≤ guess (f (x i)) (σ i) := by
    have H := (guess_prob (f (x i))).2.2 (e i) (σ i)
    simpa only [f,hd i hi] using H
  have h1 := (log_le_sub_one_of_pos (div_pos (mul_pos hc hr) hq)).trans
    (sub_le_sub (div_le_div_of_nonneg_right hh hq.le) (le_refl 1))
  rw [log_div (mul_pos hc hr).ne' hq.ne',log_mul hc.ne' hr.ne'] at h1
  unfold Observation.surprise t
  linarith only [mul_le_mul_of_nonneg_left h1 hi.le]

theorem reversible (hn : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (Q : Observation p σ x) (R : Observation p σ y)
    (e : Ω → Transcript A) (hm : HasSum (fun i => p i * (e i).1) M)
    (decode : X → Transcript A → Y) (back : Y → Transcript A → X)
    (hd : ∀ i, 0 < p i → decode (x i) (e i) = y i)
    (hb : ∀ i, 0 < p i → back (y i) (e i) = x i) :
    |Q.conditional - R.conditional| ≤ budget A M := by
  rw [abs_le]
  constructor <;> linarith [coding hn hp Q R e hm decode hd,coding hn hp R Q e hm back hb]

end Sparse.Edits

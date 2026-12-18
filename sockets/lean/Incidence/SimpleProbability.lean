import Incidence.NoPairs
import Incidence.Condition
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


theorem probability (tag : Fin k → Y) (v : Fin k → Fin d) (w : Fin k → Fin m) (n : ℕ) :
    none tag v w n = ((simple tag v w n).card:ℝ) / Fintype.card (Design n tag) := by
  have he : {e : Design n tag | (events v w e).card = 0}.toFinset = simple tag v w n := by
    ext e
    simp only [Set.mem_toFinset,Set.mem_ofPred_eq,simple,mem_filter,mem_univ,true_and,
      card_eq_zero,eq_empty_iff_forall_notMem,mem_events]
    constructor
    · intro h r i l he hh h0
      rcases lt_or_gt_of_ne hh with hlt | hgt
      · exact h (r,⟨(i,l),hlt,he⟩) h0
      · exact h (r,⟨(l,i),hgt,he.symm⟩) h0.symm
    · rintro h ⟨r,⟨⟨i,l⟩,hi,hl⟩⟩
      exact h r i l hl hi.ne
  rw [none,wireLaw,shuffle,Selection.Dist.uniform_E]
  congr 1
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← he]
  exact congrArg (fun s : Finset _ => (s.card:ℝ)) (by ext; simp)

variable [DecidableEq Y]

theorem simple_limit (tag : Fin k → Y) (v : Fin k → Fin d) (w : Fin k → Fin m) :
    Tendsto (fun n => ((simple tag v w n).card:ℝ) / Fintype.card (Design n tag))
      atTop (𝓝 (exp (-intensitySum tag v w))) :=
  (poisson tag v w).congr (probability tag v w)

theorem eventually_dense (tag : Fin k → Y) (v : Fin k → Fin d) (w : Fin k → Fin m) :
    ∀ᶠ n in atTop, (exp (-intensitySum tag v w) / 2) * Fintype.card (Design n tag) ≤
      ((simple tag v w n).card:ℝ) := by
  filter_upwards [(simple_limit tag v w).eventually (lt_mem_nhds
    (half_lt_self (exp_pos _)))] with n hn
  exact ((lt_div_iff₀ (by positivity)).mp hn).le
end Codes.Simple.ParallelPairs

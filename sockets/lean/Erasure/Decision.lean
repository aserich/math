module
public import Erasure.BitLimit

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

abbrev Decode (n d : ℕ) := Data n d → Words n d

def inside (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) (g : Decode n d) :=
  ∀ x ∈ solutions v w σ, ∀ s, g (received x s) ∈ consistent v w σ (received x s)

theorem choose_inside (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) :
    ∃ g, inside v w σ g := by
  let g : Decode n d := fun y => if h : (consistent v w σ y).Nonempty then h.choose else clear n d
  refine ⟨g,fun x hx s => ?_⟩
  have hh : (consistent v w σ (received x s)).Nonempty :=
    ⟨x,mem_consistent.mpr ⟨hx,by rw [erased_received]⟩⟩
  simpa only [g,dite_eq_left hh] using hh.choose_spec

theorem in_fibre (hx : x ∈ solutions v w σ) :
    y ∈ consistent v w σ (received x s) ↔ translate x y ∈ hidden v w σ s := by
  rw [mem_consistent,erased_received,received_iff,mem_hidden]
  constructor
  · rintro ⟨hy,ha⟩
    refine ⟨plus_solution hx hy,fun i hi => ?_⟩
    change (x i.1 i.2 ^^ y i.1 i.2) = false
    rw [ha i hi];simp
  rintro ⟨hy,ha⟩
  refine ⟨sum_self x y ▸ plus_solution hx hy,fun i hi => ?_⟩
  have hh : (x i.1 i.2 ^^ y i.1 i.2) = false := ha i hi
  cases h : x i.1 i.2 <;> cases t : y i.1 i.2 <;> simp [h,t] at hh ⊢

theorem plus_comm (x y : Words n d) : translate x y = translate y x := by
  funext i j
  exact Bool.xor_comm _ _

theorem prior_stable (hy : y ∈ solutions v w σ) (f : Words n d → ℝ) :
    (prior v w σ).E (fun x => f (translate x y)) = (prior v w σ).E f := by
  rw [prior,lottery_E,lottery_E]
  apply congrArg (· / (#(solutions v w σ):ℝ))
  apply sum_bij' (fun x _ => translate y x) (fun x _ => translate y x)
    (fun _ hx => plus_solution hy hx) (fun _ hx => plus_solution hy hx)
    (fun x _ => sum_self y x) (fun x _ => sum_self y x)
  exact fun x _ => congrArg f (plus_comm _ _)

def decoderRisk (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (s : Mask n d) (g : Decode n d) (cost : Words n d → Words n d → ℝ) :=
  (prior v w σ).E fun x => cost x (g (received x s))

theorem average_hidden (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (s : Mask n d) (g : Decode n d) (cost : Words n d → Words n d → ℝ) :
    (hidden v w σ s).card * decoderRisk v w σ s g cost =
    (prior v w σ).E fun x => ∑ y ∈ hidden v w σ s, cost (translate x y) (g (received x s)) := by
  have ht (y) (hy : y ∈ hidden v w σ s) :
      (prior v w σ).E (fun x => cost (translate x y) (g (received x s))) =
        decoderRisk v w σ s g cost := by
    refine Eq.trans ?_ (prior_stable (mem_hidden.mp hy).1 (fun t => cost t (g (received t s))))
    refine Selection.Dist.eq _ fun x => ?_
    have he : received (translate x y) s = received x s := by
      refine (received_iff _ _ _).mpr fun i hi => ?_
      change (x i.1 i.2 ^^ y i.1 i.2) = x i.1 i.2
      rw [(mem_hidden.mp hy).2 i hi];simp
    rw [he]
  rw [Selection.Dist.sum _ _ (fun x y => cost (translate x y) (g (received x s))),
    sum_congr rfl ht,sum_const,nsmul_eq_mul]


end
end OnePool.Erasure

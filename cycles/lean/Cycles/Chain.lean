module
public import Cycles.Product

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

namespace Chain
variable (H : (I → X) → ℝ) (r : Priority I)

def weight (s : Finset I) (y x : I → X) : ℝ :=
  if ∀ i ∈ s, x i = y i then exp (H x) else 0

omit [Fintype X] in
theorem weight_nn (s : Finset I) (y x : I → X) : 0 ≤ weight H s y x := by
  unfold weight
  split <;> positivity

def mass (s : Finset I) (y : I → X) := ∑ x, weight H s y x

theorem mass_pos (s : Finset I) (y : I → X) : 0 < mass H s y :=
  sum_pos' (fun x _ => weight_nn H s y x) ⟨y,mem_univ _,by simp [weight,exp_pos]⟩

@[simp] theorem mass_empty (y : I → X) : mass H ∅ y = partition H := by
  simp [mass,weight,partition]

@[simp] theorem mass_full (y : I → X) : mass H univ y = exp (H y) := by
  have hh (x : I → X) : (∀ i ∈ (univ : Finset I), x i = y i) ↔ x = y := by
    simp [funext_iff]
  simp only [mass,weight,hh]
  simp

def num (i : I) (y : I → X) (a : X) :=
  ∑ x, if x i = a then weight H (past r i) y x else 0

theorem num_pos (i : I) (y : I → X) (a : X) : 0 < num H r i y a := by
  apply sum_pos' (fun x _ => by split; exact weight_nn H _ _ _; exact le_rfl)
  refine ⟨Function.update y i a,mem_univ _,?_⟩
  have h : ∀ j ∈ past r i, Function.update y i a j = y j :=
    fun _ hj => Function.update_of_ne (fun he => (mem_past.mp hj).ne (congrArg r he)) _ _
  rw [ite_eq_left (Function.update_self ..),weight,ite_eq_left h]
  exact exp_pos _

theorem num_self (i : I) (y : I → X) :
    num H r i y (y i) = mass H (insert i (past r i)) y := by
  apply sum_congr rfl
  intro x _
  by_cases h : x i = y i <;> simp [weight,h]

theorem num_sum (i : I) (y : I → X) : ∑ a, num H r i y a = mass H (past r i) y := by
  unfold num
  rw [sum_comm]
  simp [mass]

def cond (i : I) (y : I → X) : Dist X :=
  ⟨fun a => num H r i y a / mass H (past r i) y,
    fun a => (div_pos (num_pos H r i y a) (mass_pos H _ _)).le, by
      simp only [← Finset.sum_div,num_sum,div_self (mass_pos H (past r i) y).ne']⟩

theorem cond_pos (i : I) (y : I → X) (a : X) : 0 < cond H r i y a :=
  div_pos (num_pos H r i y a) (mass_pos H _ _)

theorem cond_past (i : I) {y z : I → X} (h : ∀ j, r j < r i → y j = z j) :
    cond H r i y = cond H r i z := by
  have he (x : I → X) : weight H (past r i) y x = weight H (past r i) z x := by
    have he : (∀ j ∈ past r i, x j = y j) ↔ (∀ j ∈ past r i, x j = z j) :=
      forall_congr' fun j => forall_congr' fun hj => by rw [h j (mem_past.mp hj)]
    simp only [weight,he]
  ext a
  change num _ _ _ _ _ / mass _ _ _ = num _ _ _ _ _ / mass _ _ _
  simp only [num, mass, he]

theorem log_chain (y : I → X) :
    (∑ i, -log (cond H r i y (y i))) + H y = log (partition H) := by
  have h (i : I) : -log (cond H r i y (y i)) =
      (-log (mass H (insert i (past r i)) y)) - (-log (mass H (past r i) y)) := by
    change -log (num H r i y (y i) / mass H (past r i) y) = _
    rw [num_self,log_div (mass_pos H _ _).ne' (mass_pos H _ _).ne']
    ring
  simp_rw [h]
  rw [scan r (fun s => -log (mass H s y)),mass_full,log_exp,mass_empty]
  ring
variable [LinearOrder X] [OrderBot X]

def cuts : Grid := Grid.Of (univ.image fun a : Priority I × I × (I → X) × X =>
  (cond H a.1 a.2.1 a.2.2.1).tail a.2.2.2)

omit [OrderBot X] in
theorem cuts_mem (i : I) (y : I → X) (a : X) :
    (cond H r i y).tail a ∈ (cuts H).pts :=
  Grid.mem_Of (mem_image.mpr ⟨(r,i,y,a),mem_univ _,rfl⟩) (Dist.tail_bounds ..)

def sample (u : I → ℝ) : I → X :=
  (measure (fun i => (r i).val)).wf.fix (C := fun _ => X) (fun i prev =>
    (cond H r i (fun j => if h : r j < r i then prev j h else ⊥)).draw (u i))

theorem sample_eq (u : I → ℝ) (i : I) :
    sample H r u i = (cond H r i (sample H r u)).draw (u i) := by
  conv => lhs; unfold sample; rw [WellFounded.fix_eq]
  congr 1
  apply cond_past
  intro j h
  exact dite_eq_left h

theorem sample_causal {u v : I → ℝ} (i : I) (h : ∀ j, r j ≤ r i → u j = v j) :
    sample H r u i = sample H r v i := by
  induction i using (measure (fun i => (r i).val)).wf.induction with
  | h i ih =>
    have hc : cond H r i (sample H r u) = cond H r i (sample H r v) :=
      cond_past H r _ fun j hj => ih j hj (fun k hk => h k (hk.trans hj.le))
    rw [sample_eq H r u i,sample_eq H r v i,h i le_rfl,hc]

def outcome (u : I → (cuts H).X) := sample H r (fun j => (u j).val)
def kernel (u : I → (cuts H).X) (i : I) := cond H r i (outcome H r u)

theorem kernel_past {u v : I → (cuts H).X} (i : I) (h : ∀ j, r j < r i → u j = v j) :
    kernel H r u i = kernel H r v i :=
  cond_past _ _ _ (fun j hj => sample_causal _ _ j (fun k hk =>
    congrArg Subtype.val (h k (lt_of_le_of_lt hk hj))))

theorem output (u : I → (cuts H).X) (i : I) :
    outcome H r u i = (kernel H r u i).draw (u i).val := sample_eq .. 

theorem selected (u : I → (cuts H).X) (i : I) (a : X) :
    a ≤ outcome H r u i ↔ (u i).val ≤ (kernel H r u i).tail a := by
  rw [output,Dist.draw_ge _ _ ((cuts H).bound _ (u i).property).2]

def seeds := (cuts H).law.iid I

theorem at_site (i : I) :
    (seeds H).E (fun u => -log (kernel H r u i (outcome H r u i))) =
      (seeds H).E (fun u => (kernel H r u i).H) := by
  unfold seeds
  rw [← Dist.resample (cuts H).law i]
  apply Dist.eq
  intro u
  have h (t : (cuts H).X) : kernel H r (Function.update u i t) i = kernel H r u i :=
    kernel_past _ _ _ (fun j hj => Function.update_of_ne
      (fun he => hj.ne (congrArg r he)) _ _)
  have he (t : (cuts H).X) : outcome H r (Function.update u i t) i =
      (kernel H r u i).draw t.val := by rw [output,h,Function.update_self]
  have hm := (kernel H r u i).draw_law (cuts H) (cuts_mem H r i _)
  simp only [he,h, Dist.H_eq]
  exact (Dist.image_E _ (fun t : (cuts H).X => (kernel H r u i).draw t.val)
    (fun x => -log (kernel H r u i x))).symm.trans (by rw [hm])

/-- Exact chain-rule identity for the sampled conditional laws. -/
theorem exact_pressure :
    (seeds H).E (fun u => (∑ i, (kernel H r u i).H) + H (outcome H r u)) =
    log (partition H) := by
  rw [Dist.add, Dist.sum]
  simp_rw [← at_site H r]
  rw [← Dist.sum, ← Dist.add]
  exact ((seeds H).eq (fun u => log_chain H r (outcome H r u))).trans (Dist.const ..)

end Chain
end
end Cycles

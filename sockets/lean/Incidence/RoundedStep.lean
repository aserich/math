module
public import Incidence.Enclosure

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


def incident (i : Edge) := (checks (w i)).erase i
def others (i : Edge) := (bits (v i)).erase i
def checkQ (up : Bool) (x : V) (i : Edge) :=
  Q - roundQ (!up) (product (incident i) (comp x)) ((incident i).length-1)

def advance (e : ℕ) (y : V) (i : Edge) :=
  output e (v i) * product (others i) y

def step (e : ℕ) (up : Bool) (x : V) (i : Edge) :=
  roundQ up (advance e (checkQ up x) i) (others i).length

theorem step_valid (e b x) : Valid (step e b x) := fun _ => round_le ..
theorem check_valid (b x) : Valid (checkQ b x) := fun _ => Nat.sub_le ..

variable {x : V} {e : ℕ}
theorem at_check (hx : Valid x) (i : Edge) :
    (product (incident i) (comp x) : ℝ) / (Q:ℝ)^((incident i).length-1+1) =
      success ((atCheck w (w i)).erase i) (point x) := by
  obtain ⟨hl,he,_⟩ := checks_def (w i)
  rw [incident,Nat.sub_add_cancel (show 1 ≤ ((checks (w i)).erase i).length from check_pos i),read_success (hl.erase i) hx,erase_eq hl,he]

theorem check_box (hx : Valid x) :
    point (checkQ false x) ≤ response w (point x) ∧
    response w (point x) ≤ point (checkQ true x) := by
  constructor <;> intro i <;>
    simp only [point, checkQ, complement_read (round_le _ _ _),response,
      ← at_check hx i,Bool.not_false,Bool.not_true,sub_le_sub_iff_left]
  · apply round_up
    rw [at_check hx i]
    exact (success_mem _ (point_mem hx)).2
  exact round_down _ _

def advanceReal (ε : ℝ) (y : Point) (i : Edge) :=
  noise ε (v i) * ∏ j ∈ (variableSet v (v i)).erase i, y j

theorem advance_read (e : ℕ) (y : V) (i : Edge) :
    (advance e y i : ℝ) / (Q:ℝ)^((others i).length+1) =
    advanceReal (readQ e) (point y) i := by
  obtain ⟨hl,he,_⟩ := bits_def (v i)
  rw [advanceReal,← output_read,pow_succ',advance,Nat.cast_mul,← div_mul_div_comm,
    others,product_read (hl.erase i),erase_eq hl,he]
  rfl

theorem advance_le (he : e ≤ Q) {z y : Point} (hz : z ∈ Cube 15) (hle : z ≤ y) :
    advanceReal (readQ e) z ≤ advanceReal (readQ e) y := fun _ =>
  mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => hz.1 j) (fun j _ => hle j))
    ((noise_mem (read_mem he)).1 _)

theorem step_box (he : e ≤ Q) (hx : Valid x) :
    point (step e false x) ≤ T (readQ e) (point x) ∧
    T (readQ e) (point x) ≤ point (step e true x) := by
  obtain ⟨hl,hu⟩ := check_box hx
  constructor
  · intro i
    refine le_trans (round_down _ _) ?_
    rw [advance_read]
    exact advance_le he (point_mem (check_valid _ x)) hl i
  intro i
  refine (advance_le he (response_mem w (point_mem hx)) hu i).trans ?_
  rw [← advance_read]
  apply round_up
  rw [advance_read,advanceReal]
  have h := point_mem (check_valid true x)
  exact (mul_le_of_le_one_left (prod_nonneg fun j _ => h.1 j)
    ((noise_mem (read_mem he)).2 _)).trans (prod_le_one₀ (fun j _ => h.1 j) (fun j _ => h.2 j))

end Codes.BEC.AR4JA

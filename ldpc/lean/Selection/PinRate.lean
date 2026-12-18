module
public import Selection.Pin

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {s : ℝ}

def coordinate (c : Q) : Q → ℝ := fun i => 1 + atom c i

def pins (Q : Type) [Fintype Q] : Rate Q := ∑ c, point (coordinate c)

def indicator (i : Fin n) (c : Q) (z : Config Q n) := atom c (z i)

def pinRate (Q : Type) [Fintype Q] (n : ℕ) (s : ℝ) :=
  s • sites n (pins Q)

theorem pins_apply (f : (Q → ℝ) → ℝ) : pins Q f = ∑ c, f (coordinate c) := by
  simp only [pins,Finset.sum_apply,point]

theorem coord_bounds (c i : Q) : coordinate c i ∈ Set.Icc (1:ℝ) 2 := by
  unfold coordinate
  exact ⟨le_add_of_nonneg_right ((atom c).nn _),by linarith [(atom c).le i]⟩

omit [Fintype Q] in
theorem marked_sum {X : Type} {J : Type*} (s : Finset J) {G : J → Rate X}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (h : ∀ j ∈ s, Marked (G j) a b) :
    Marked (∑ j ∈ s, G j) a b :=
  ⟨valid_sum _ hb fun _ hj => (h _ hj).toValid,ha,
    support_sum _ fun _ hj => (h _ hj).slab⟩

theorem pins_marked (Q : Type) [Fintype Q] (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 2 ≤ b) :
    Marked (pins Q) a b := by
  have hb' : (1:ℝ) ≤ b := by linarith
  exact marked_sum univ ha.1 hb' fun c _ => Marked.single ha.1 hb' fun i =>
    ⟨ha.2.trans (coord_bounds c i).1,(coord_bounds c i).2.trans hb⟩

theorem pin_valid (Q : Type) [Fintype Q] (n : ℕ) (hs : 0 ≤ s) :
    Valid (pinRate Q n s) 2 :=
  (((pins_marked Q ⟨le_rfl,zero_le_one⟩ le_rfl).sites_marked n).scale hs).toValid

theorem pins_mass (Q : Type) [Fintype Q] : mass (pins Q) = Fintype.card Q := by
  simp [mass,pins_apply]

theorem pin_mass (Q : Type) [Fintype Q] (n : ℕ) (s : ℝ) :
    mass (pinRate Q n s) = s * (n * (Fintype.card Q : ℝ)) := by
  rw [pinRate,mass_smul,sites_mass,pins_mass]

theorem pin_apply (F : (Config Q n → ℝ) → ℝ) (s : ℝ) :
    pinRate Q n s F = s * ∑ i, ∑ c, F (liftSite i (coordinate c)) := by
  simp only [pinRate,Pi.smul_apply,smul_eq_mul,sites_apply,pins_apply]

theorem coord_sum (z : Q) : ∑ c, (1 - coordinate c z) = (-1 : ℝ) := by
  classical
  have hh (c : Q) : 1 - coordinate c z = - (if c = z then (1:ℝ) else 0) := by
    change 1 - (1 + if c = z then (1:ℝ) else 0) = _
    ring
  simp [hh]

theorem pin_drift (s : ℝ) (z : Config Q n) :
    drift (pinRate Q n s) z = exp (-s * n) := by
  rw [drift,pin_apply]
  congr 1
  simp only [liftSite,coord_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem pin_likelihood (s : ℝ) (q : Dist (Config Q n)) (i : Fin n) (c : Q) :
    (q : Config Q n → ℝ) * drift (pinRate Q n s) * liftSite i (coordinate c) =
    exp (-s * n) • ((q : Config Q n → ℝ) * liftSite i (coordinate c)) := by
  ext z
  simp only [Pi.mul_apply,pin_drift,Pi.smul_apply,smul_eq_mul]
  ring

theorem pin_pred (q : Dist (Config Q n)) (i : Fin n) (c : Q) :
    q.E (liftSite i (coordinate c)) ∈ Set.Icc (1:ℝ) 2 :=
  q.bounds fun _ => coord_bounds _ _

theorem cov_coord (q : Dist (Config Q n)) (f : Config Q n → ℝ) (i : Fin n) (c : Q) :
    covariance q f (liftSite i (coordinate c)) = covariance q f (indicator i c) := by
  have he : liftSite i (coordinate c) = fun z : Config Q n => 1 + indicator i c z := rfl
  rw [he,covariance,covariance]
  simp only [mul_add,mul_one,Dist.add,Dist.const]
  ring

theorem pin_pay (s : ℝ) (q : Dist (Config Q n)) (f : Config Q n → ℝ) (i : Fin n)
    (c : Q) :
    exp (-s*n) * ((covariance q f (indicator i c))^2 / 2) ≤
      weighted q (surprise q f) ((q : Config Q n → ℝ) * drift (pinRate Q n s) *
        liftSite i (coordinate c)) := by
  have hn : 0 ≤ liftSite (Q := Q) i (coordinate c) :=
    fun z => zero_le_one.trans (coord_bounds c (z i)).1
  have hh := pin_pred q i c
  have hp := zero_lt_one.trans_le hh.1
  rw [pin_likelihood,weighted_scale q _ (mul_nonneg (show (0:Config Q n → ℝ) ≤ q
    from q.nn) hn) (exp_pos _).le,weighted_surprise q f hn hp,cov_coord]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hp hh.2)
    (exp_pos _).le

end
end Selection


module
public import ModuleSAT.Along

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {f g : Rate G} {r : ℝ}

def firstCost (x : Rate G) : Rate G := fun U => charge x (cost U)
def discount (x : Rate G) : Rate G := fun U => firstCost x ⊤ - firstCost x U
def redundant (x : Rate G) (s : ℝ) :=
  along x hsize s - hsize (⊤ : AddSubgroup G) + s * firstCost x ⊤

theorem discount_anti (hx : 0 ≤ x) : Antitone (discount x) :=
  fun _ _ he => sub_le_sub le_rfl (charge_mono hx (fun C => cost_mono he C))

theorem discount_eq (x : Rate G) (s : ℝ) :
    along x (discount x) s = firstCost x ⊤ - charge x (bill (site (s • x))) := by
  unfold along bill
  rw [charge_E _ _ (fun U C => cost U C)]
  unfold discount
  rw [Dist.sub,Dist.const]
  rfl

theorem redundant_deriv (hx : 0 ≤ x) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (redundant x) (along x (discount x) s) s := by
  refine (((along_deriv hx hsize hs).sub_const (hsize ⊤)).add
    ((hasDerivAt_id' s).mul_const (firstCost x ⊤))).congr_deriv ?_
  rw [discount_eq,one_mul,add_comm]
  rfl

theorem redundant_ct (x : Rate G) : Continuous (redundant x) :=
  ((along_ct x _).sub continuous_const).add (continuous_id.mul continuous_const)

theorem redundancy_bound (hx : 0 ≤ x) (ht : 0 < t) (hr : 0 < r)
    (hu : charge x (hit ⊤) ≤ r) :
    r * lit r t * redundant x t ≤
      (firstCost x ⊤ - charge x (bill (site (t • x)))) * (t*r - lit r t) := by
  rw [← discount_eq]
  exact poisson_chord hr ht (along_ct x _) (by rw [along_start];exact sub_self _)
    (along_response hx r _) (along_mono hx (arrive_mono hx hu (discount_anti hx)))
    (redundant_ct x) (by simp [redundant,along_start]) (redundant_deriv hx)

theorem redundant_coarse (hx : 0 ≤ x) (ht : 0 ≤ t) :
    redundant x t ≤ t * (firstCost x ⊤ - charge x (bill (site (t • x)))) := by
  have he := site_support (smul_nonneg ht hx) le_rfl (.inl
    (Freer.of_le (smul_nonneg ht hx)))
  rw [site_zero,point_E,charge_diff,charge_scale,
    show charge (0 : Rate G) (bill (site (t • x))) = 0 by simp [charge]] at he
  unfold redundant along
  linarith

end
end ModuleSAT


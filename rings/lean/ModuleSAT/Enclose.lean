module
public import ModuleSAT.Growth
public import ModuleSAT.Onset

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}

def gridPressure (w : Marks G F k) (H : AddSubgroup F) (t : ℝ) (n : ℕ) [NeZero n] :=
  t * hsize H + gridValue w t n - gridValue (quotientLaw w H) t n

def lowerD (w : Marks G F k) (H : AddSubgroup F) (t : ℝ) (n : ℕ) [NeZero n] :=
  gridPressure w H t n - meshError G (F ⧸ H) k t n

def upperD (w : Marks G F k) (H : AddSubgroup F) (t : ℝ) (n : ℕ) [NeZero n] :=
  gridPressure w H t n + meshError G F k t n

theorem grid_pressure_bounds (w : Marks G F k) (H : AddSubgroup F) (ht : 0 ≤ t)
    (n : ℕ) [NeZero n] :
    pressure w H t ∈ Set.Icc (lowerD w H t n) (upperD w H t n) := by
  obtain ⟨hl,hu⟩ := grid_enclosure w ht n
  obtain ⟨hl',hu'⟩ := grid_enclosure (quotientLaw w H) ht n
  unfold lowerD upperD gridPressure pressure
  exact ⟨by linarith,by linarith⟩

theorem mesh_tight (G F : Type) [AddCommGroup G] [Finite G] [Finite F] (k : ℕ) (s : ℝ) :
    Vanishes (fun n => meshError G F k s (n+1)) := by
  refine (qn_vanish.left (slopeCost G F k s * (2 * Fintype.card (AddSubgroup G)))).congr ?_
  exact Eventually.of_forall fun _ => by unfold meshError qn;rw [Nat.cast_succ];ring

theorem grid_pressure_limits (w : Marks G F k) (H : AddSubgroup F) (ht : 0 ≤ t) :
    Tendsto (fun n => lowerD w H t (n+1)) atTop (𝓝 (pressure w H t)) ∧
    Tendsto (fun n => upperD w H t (n+1)) atTop (𝓝 (pressure w H t)) := by
  have he : Tendsto (fun n => gridPressure w H t (n+1)) atTop (𝓝 (pressure w H t)) :=
    ((grid_converges w ht).const_add (t*hsize H)).sub (grid_converges (quotientLaw w H) ht)
  have hl := he.sub (show Tendsto _ _ _ from mesh_tight G (F ⧸ H) k t)
  have hu := he.add (show Tendsto _ _ _ from mesh_tight G F k t)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  exact ⟨hl,hu⟩

theorem exact_zero_test (hk : 3 ≤ k) (ht : 0 < t) (hs : t < s)
    (n : ℕ) [NeZero n]
    (h : upperD (iid p k) H s n < (s-t)*log 2*safety p k H t n) :
    pressure (iid p k) H t = 0 := by
  have hu := (grid_pressure_bounds (iid p k) H (ht.trans hs).le n).2
  exact ((pressure_nn (iid p k) H ht.le).eq_or_lt.resolve_right
    (fun hp => by linarith [growth_grid hk ht hs hp n])).symm

theorem exact_zero_finds (hk : 2 ≤ k) (ht : 0 < t) (hs : t < s)
    (hz : pressure (iid p k) H s = 0) : ∀ᶠ n in atTop,
    upperD (iid p k) H s (n+1) < (s-t)*log 2*safety p k H t (n+1) := by
  obtain ⟨c,hc,hu⟩ := safety_positive p hk H ht
  have hh := (grid_pressure_limits (iid p k) H (ht.trans hs).le).2
  rw [hz] at hh
  have he := mul_pos (sub_pos.mpr hs) log2_pos
  filter_upwards [hu,hh.eventually_lt_const (mul_pos he hc)] with n hn hc
  exact hc.trans_le (mul_le_mul_of_nonneg_left hn he.le)

end
end ModuleSAT


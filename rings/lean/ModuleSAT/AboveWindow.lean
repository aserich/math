module
public import ModuleSAT.WindowGate

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}
  {M N : ℕ → ℕ} {u' v' : ℕ → ℝ} {c : ℝ}

theorem satProb_eq [NeZero n] (p : Dist (G →+ F)) (q : Dist F) (k m : ℕ) :
    satProb p q k n m =
      chance (iid ((distinctRow (iid p k) n).prod q) m) sat := by
  simp only [satProb,experiment,chance,sat_iff]
  exact (iid_zip _ _ _ (fun Z b => mask (∃ x, mat Z x = b))).symm

theorem sat_nonneg [NeZero n] (p : Dist (G →+ F)) (q : Dist F) (k m : ℕ) :
    0 ≤ satProb p q k n m := by rw [satProb_eq];exact chance_nn _ _

theorem sat_antitone [NeZero n] (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) :
    Antitone (satProb p q k n) := by
  intro l m hl
  rw [satProb_eq,satProb_eq,← chance_select _ (Fin.castLE_injective hl)]
  apply chance_mono
  rintro B ⟨x,hx⟩
  exact ⟨x,fun i => hx _⟩

theorem sat_compare {C : Type} {f : C → ℝ} {a : C → ℕ → ℕ}
    (hu : ∀ b : ℝ, 0 < b → ∃ j, f j < b)
    (hj : ∀ j, Tendsto (fun n => satProb p q k (n+1) (a j n)) atTop (𝓝 (f j)))
    (hm : ∀ j, ∀ᶠ n in atTop, a j n ≤ M n) :
    Vanishes (fun n => satProb p q k (n+1) (M n)) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    lt_of_lt_of_le hb (sat_nonneg _ _ _ _),fun b hb => ?_⟩
  obtain ⟨j,hb⟩ := hu b hb
  filter_upwards [hm j,(hj j).eventually_lt_const hb] with n hn he
  exact lt_of_le_of_lt (sat_antitone _ _ _ hn) he

theorem First.single_above (h : First p q k 1) (hk : 2 ≤ k)
    (hm : Tendsto M atTop atTop) :
    Vanishes (fun n => satProb p q k (n+1) (M n)) := by
  have hh : intensity (iid p k) q 1 ≤ 1 :=
    le_of_tendsto (single_hit (iid p k) q (by omega)) (Eventually.of_forall fun _ => hit_le _ _ _)
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hh) (sub_lt_self (1:ℝ) (h.intensity_pos hk))
  exact sat_compare (a := fun j _ => j) (fun _ hb => (he.eventually_lt_const hb).exists)
    (h.single hk) (fun j => hm.eventually (eventually_ge_atTop j))

theorem First.above (h : First p q k l) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hm : Tendsto (fun n => (M n:ℝ)/treeScale l n) atTop atTop) :
    Vanishes (fun n => satProb p q k (n+1) (M n)) := by
  let f (s : ℝ) := exp (-(s^l/l.factorial * intensity (iid p k) q l))
  have he : Tendsto f atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_pow_atTop (n := l) (by omega)).atTop_div_const (r := (l.factorial:ℝ))
      (by exact_mod_cast Nat.factorial_pos l)).atTop_mul_const (h.intensity_pos hk))
  refine sat_compare (C := Set.Ioi (0:ℝ)) (f := fun j => f j)
    (a := fun j n => ⌊j.val * treeScale l n⌋₊) ?_
    (fun j => h.window hk hl (window_floor hl j.property)) ?_
  · intro b hb
    obtain ⟨c,hc,he⟩ := ((eventually_gt_atTop 0).and (he.eventually_lt_const hb)).exists
    exact ⟨⟨c,hc⟩,he⟩
  intro j
  filter_upwards [hm.eventually (eventually_ge_atTop j.val)] with n hn
  exact Nat.floor_le_of_le ((le_div_iff₀ (scale_pos l n)).mp hn)

end
end ModuleSAT


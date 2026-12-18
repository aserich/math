module
public import UE.Bracket

@[expose] public section
open UE UE.Statement Real Filter Topology Finset
noncomputable section
namespace UE.Predicate
variable {k : ℕ}

theorem density_limit {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [Nonempty A]
    (hk : 3 ≤ k) (weight : M → ℝ) (hn : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (R : M → (Fin k → A) → Prop)
    (hu : ∀ i j x, ∃! a, R i (Function.update x j a))
    {z : ℝ} (hz : 0 < z) (he : z*(exp z-1)/(exp z-1-z) = k)
    (m : ℕ → ℕ) {α : ℝ} (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 α))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (α < g k z → ∀ l : ℕ, ∀ᶠ n in atTop, ∀ d,
      probability weight R d n (m n) (fun D => ¬(D.Nonempty ∧
        |(D.card:ℝ)*(Fintype.card A:ℝ)^(m n)/(Fintype.card A:ℝ)^n - 1| ≤ ε ∧
        averageTV D l ≤ ε)) ≤ δ) ∧
    (g k z < α → ∃! y, z < y ∧ g k y = α ∧
      ∀ p : ℝ, 0 < p → p < 1 - exp (-y) → ∀ᶠ n in atTop, ∀ d,
        probability weight R d n (m n) (fun D => ¬∃ S : Finset (Fin n), p*n ≤ (S.card:ℝ) ∧
          ∀ x ∈ D, ∃ a : A, (∀ i, 0 < weight i → R i (fun _ => a)) ∧
          (S.card:ℝ) ≤ (S.filter (fun j => x j = a)).card + ε*n) ≤ δ) := by
  obtain ⟨hl,hh⟩ := universal hk weight hn hs R hu hz he hε hδ
  constructor
  · intro ha l
    obtain ⟨c,hc,hc'⟩ := exists_between ha
    have h0 : 0 ≤ α := ge_of_tendsto hm (Eventually.of_forall fun _ => by positivity)
    filter_upwards [hl c (h0.trans hc.le) hc' l,hm.eventually (gt_mem_nhds hc),
      eventually_gt_atTop 0] with n ht hn' hp
    exact ht _ ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn').le
  · intro ha
    obtain ⟨y,⟨hy,hg⟩,uniq⟩ := upper_exists hk hz he ha
    refine ⟨y,⟨hy,hg,?_⟩,fun w hw => uniq w ⟨hw.1,hw.2.1⟩⟩
    intro p hp hp'
    obtain ⟨c,hc,hhi⟩ := hh y hy p hp hp'
    filter_upwards [hhi,hm.eventually (lt_mem_nhds (hc.trans_eq hg)),
      eventually_gt_atTop 0] with n ht hn' hpos
    exact ht _ ((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hn').le

theorem binary_parity (R : (Fin k → Fin 2) → Prop)
    (hu : ∀ j x, ∃! a, R (Function.update x j a)) :
    ∃ b : Fin 2, ∀ x, R x ↔ ∑ i, x i = b := by
  classical
  let b : Fin 2 := if R (fun _ => 0) then 0 else 1
  refine ⟨b,?_⟩
  have aux (s : Finset (Fin k)) : ∀ x : Fin k → Fin 2, (∀ i, i ∉ s → x i = 0) →
      (R x ↔ ∑ i, x i = b) := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      rw [show x = (fun _ => 0) from funext fun i => hx i (notMem_empty _)]
      by_cases h : R (fun _ => 0) <;> simp [b,h]
    | @insert j s hj ih =>
      intro x hx
      have h := ih (Function.update x j 0) (by
        intro i hi
        by_cases h : i = j
        · simp [h]
        · simpa [h] using hx i (by simp [h,hi]))
      obtain ⟨a,ha,ha'⟩ := hu j x
      have hR (v : Fin 2) : R (Function.update x j v) ↔ v = a :=
        ⟨fun hv => ha' v hv,fun e => e.symm ▸ ha⟩
      rw [hR,sum_update_of_mem (mem_univ j)] at h
      suffices hh : ∀ v, R (Function.update x j v) ↔ ∑ i, Function.update x j v i = b by
        simpa using hh (x j)
      intro v
      rw [hR,sum_update_of_mem (mem_univ j)]
      generalize (∑ i ∈ univ \ {j}, x i) = t at *
      generalize b = b' at *
      revert h
      exact (by decide : ∀ a t b' v : Fin 2, (0 = a ↔ 0 + t = b') →
        (v = a ↔ v + t = b')) a t b' v
  exact fun x => aux univ x (by simp)
end UE.Predicate

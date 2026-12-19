module
public import ModuleSAT.Avoid

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}

variable [NeZero n]

theorem lost_gap (w : Marks G F k) (q : Dist F)
    (hj : J ⊆ family m l) (hc : S.card = l) (hs : S ∉ J) :
    lost w q n (apart J S) S ≤ lost w q n J S +
      hitRate w q n l * ((m:ℝ)*k*treeSize k l / n) := by
  let P := systemLaw w q n m
  have hh : lost w q n (apart J S) S ≤ chance P
      (fun B => (pattern B S ∧ absent J B) ∨ (pattern B S ∧ touches B S)) := by
    apply chance_mono
    rintro B ⟨hp,hb⟩
    by_cases h : touches B S
    · exact Or.inr ⟨hp,h⟩
    refine Or.inl ⟨hp,fun T ht he => hb T (mem_filter.mpr ⟨ht,?_⟩) he⟩
    exact of_not_not fun h' => h (he.cross (fun h => hs (h.symm ▸ ht))
      (hc.trans (family_mem.mp (hj ht)).symm) h')
  exact (hh.trans (chance_pair _ _ _)).trans (add_le_add (le_refl _) (outside_count w q hc))

def errorRate (k l m n : ℕ) (u : ℝ) :=
  (m:ℝ)*k*treeSize k l / n + ((l:ℝ) * m.choose (l-1)) * u

theorem hit_nonneg (w : Marks G F k) (q : Dist F) (l : ℕ) : 0 ≤ hitRate w q n l :=
  chance_nn _ _

theorem hit_le (w : Marks G F k) (q : Dist F) (l : ℕ) : hitRate w q n l ≤ 1 :=
  chance_le _ _

theorem dependence (w : Marks G F k) (q : Dist F)
    (hj : J ⊆ family m l) (hc : S.card = l) (hs : S ∉ J) :
    |lost w q n J S - hitRate w q n l * voidProb w q n J| ≤
      hitRate w q n l * errorRate k l m n (hitRate w q n l) := by
  have ht := hit_nonneg (n := n) w q l
  have he := apart_loss (n := n) w q J hc
  have ha := mul_le_mul_of_nonneg_left (void_mono (n := n) w q
    (show apart J S ⊆ J from filter_subset _ _)) ht
  have hu := mul_le_mul_of_nonneg_left (void_gap (n := n) w q hj hc) ht
  have hb : lost w q n J S ≤ lost w q n (apart J S) S :=
    chance_mono _ fun _ h => ⟨h.1,fun _ hh => h.2 _ (mem_filter.mp hh).1⟩
  have hd := lost_gap (n := n) w q hj hc hs
  have hn : 0 ≤ hitRate w q n l * ((m:ℝ)*k*treeSize k l / n) := by positivity
  have hnn : 0 ≤ hitRate w q n l * (((l:ℝ) * m.choose (l-1)) * hitRate w q n l) := by positivity
  unfold errorRate
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem singles (w : Marks G F k) (q : Dist F) (hj : J ⊆ family m 1) :
    voidProb w q n J = (1 - hitRate w q n 1)^J.card := by
  induction J using Finset.induction_on with
  | empty => simp [voidProb,chance,absent,mask]
  | @insert S J hs ih =>
    obtain ⟨hc,hh⟩ := insert_subset_iff.mp hj
    have hu : apart J S = J := by
      apply filter_true_of_mem
      intro T ht
      obtain ⟨a,rfl⟩ := card_eq_one.mp (family_mem.mp hc)
      obtain ⟨b,rfl⟩ := card_eq_one.mp (family_mem.mp (hh ht))
      simpa using show a ≠ b from fun h => hs (h ▸ ht)
    have he := apart_loss (n := n) w q J (family_mem.mp hc)
    rw [hu] at he
    rw [void_step,he,ih hh,card_insert_of_notMem hs,pow_succ]
    ring

end
end ModuleSAT


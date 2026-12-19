module
public import ModuleSAT.Weighted

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

def surplus (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) (η c : ℝ) :=
  ∀ {n m d : ℕ} [NeZero n] (Z : Batch G F k n m) (b : Config F m) (v : Fin d → Fin n),
    frequent p (targets p q k) η (empirical (homogeneous Z ⊓ hold G v)) →
    ∀ u, chance (equations (iid p k) q n) (consistent Z b v u) ≤ exp (-c)

theorem surplus_exists (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ surplus p q k ε c := by
  obtain ⟨u₁,h₁,h₁'⟩ := (iid p k).floor_mass
  obtain ⟨u₂,h₂,h₂'⟩ := q.floor_mass
  let c := u₁ * ((ε / Fintype.card G)^k * u₂)
  refine ⟨c,by unfold c;positivity,?_⟩
  rintro n m d hn Z b v ⟨K,hK,hh⟩ u
  obtain ⟨T,a,y,ha,hy,ht,hb⟩ := excluded_mark hK Z b v u
  have hn := NeZero.pos n
  have hr : ε / Fintype.card G ≤ T.card / (n:ℝ) := by
    rw [site_ratio,lt_div_iff₀ (by positivity)] at hh
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (T.card:ℝ)]
    exact hh.le.trans (by exact_mod_cast ht)
  have hu := row_block (E := fun r => ¬consistent Z b v u r) (iid p k) q a y T hb
  have hx : c ≤ chance (equations (iid p k) q n) (fun r => ¬consistent Z b v u r) := by
    refine le_trans ?_ hu
    exact mul_le_mul (h₁' _ ha) (mul_le_mul (pow_le_pow_left₀ (by positivity) hr _)
      (h₂' _ hy) h₂.le (by positivity)) (by positivity) ha.le
  rw [chance_not] at hx
  linarith [Real.add_one_le_exp (-c)]

def extendable (Z : Batch G F k n m) (b : Config F m) (B : Instance G F k n l) :=
  ∃ x, mat Z x = b ∧ ∀ j, satisfies x (B j)

variable [NeZero n]

def nextSuccess (w : Marks G F k) (q : Dist F) (l : ℕ) (Z : Batch G F k n m) :=
  (iid q m).E fun b => chance (iid (equations w q n) l) (extendable Z b)

theorem extend_eq (w : Marks G F k) (q : Dist F) (m l : ℕ) :
    success w q n (m+l) = (draws w n m).E (nextSuccess w q l) := by
  simp only [success,chance,iid_append _ m l]
  unfold draws nextSuccess
  rw [← iid_zip (rowLaw w n) q m (fun Z b =>
    chance (iid (equations w q n) l) (extendable Z b))]
  refine Dist.eq _ fun A => Dist.eq _ fun B => ?_
  simp only [extendable,sat,Fin.forall_fin_add,Fin.append_left,Fin.append_right,satisfies,
    funext_iff,mat_apply,Function.comp_apply]

theorem record_bound {v : Fin d → Fin n} (hs : surplus p q k ε c)
    (hf : frequent p (targets p q k) ε (empirical (homogeneous Z ⊓ hold G v)))
    (b : Config F m) (l : ℕ) :
    chance (iid (equations (iid p k) q n) l) (extendable Z b) ≤
      exp (d * log (Nat.card G) - l*c) := by
  let P := equations (iid p k) q n
  refine le_trans (chance_boole _ (univ : Finset (Config G d))
    (fun u B => ∀ j, consistent Z b v u (B j)) ?_) ?_
  · rintro B ⟨x,hx,he⟩
    exact ⟨record v x,mem_univ _,fun j => ⟨x,hx,rfl,he j⟩⟩
  have hu (u : Config G d) :
      chance (iid P l) (fun B => ∀ j, consistent Z b v u (B j)) ≤ exp (-c) ^ l := by
    rw [iid_every]
    exact pow_le_pow_left₀ (chance_nn _ _) (hs Z b v hf u) _
  refine le_trans (sum_le_card_nsmul _ _ _ (fun u _ => hu u)) ?_
  rw [card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.card_eq_fintype_card,sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log
      (by positivity),← mul_neg,Real.exp_nat_mul]

end
end ModuleSAT


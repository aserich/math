module
public import ModuleSAT.Needle

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

def tally (a : ℝ) : List (AddSubgroup G) → Rate G
  | [] => 0
  | C::u => tally a u + needle C (1/a)

theorem tally_nn (ha : 0 < a) (u : List (AddSubgroup G)) : 0 ≤ tally a u := by
  induction u with
  | nil => exact le_rfl
  | cons C u ih => exact add_nonneg ih (needle_nn _ (by positivity))

variable [NeZero n]

def probes (n : ℕ) [NeZero n] : List (AddSubgroup G) → Ensemble G n
  | [] => point ⊤
  | C::u => probes n u ⊠ₘ unary n C

theorem probes_spread (u : List (AddSubgroup G)) :
    Spread (probes n u) (u.length * log (Nat.card G)^2) := by
  induction u with
  | nil => simpa [probes] using Spread.top (G := Config G n)
  | cons C u ih =>
    rw [probes,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact ih.join (unary_spread C)

theorem probes_rect (h : 0 < probes n u L) : ∃ U, L = rectangle U := by
  induction u generalizing L with
  | nil =>
    rw [probes,point_eq] at h
    by_cases he : L = ⊤
    · exact ⟨_,he.trans rect_top.symm⟩
    rw [drop he] at h
    exact (lt_irrefl _ h).elim
  | cons C u ih =>
    obtain ⟨M,W,hm,hw,rfl⟩ := join_pos (show 0 < (probes n u ⊠ₘ unary n C) L from h)
    obtain ⟨U,rfl⟩ := ih hm
    unfold unary at hw
    obtain ⟨p,_,rfl⟩ := (uni n).exists_image hw
    exact ⟨_,rect_cut U p C⟩

theorem probes_proj (u : List (AddSubgroup G)) (p : Fin n) (C : AddSubgroup G) :
    (probes n (C::u)).image (fun L => proj L p) =
      (probes n u).image (fun L => proj L p) ⊠ₘ ticket p C := by
  apply Dist.ext_E
  intro f
  simp only [probes,unary,ticket,join_E,Dist.image_E]
  apply eq_on_pos
  intro M hm
  obtain ⟨U,rfl⟩ := probes_rect hm
  apply Dist.eq
  intro q
  rw [rect_cut,rectangle_proj,rectangle_proj]

theorem probes_order (ha : 0 < a) (hn : (n:ℝ) = a+1)
    (u : List (AddSubgroup G)) (p : Fin n) :
    Below (site (tally a u)) ((probes n u).image (fun L => proj L p)) := by
  induction u with
  | nil =>
    intro f _
    rw [probes,tally,site_zero,point_E,Dist.image_E,point_E]
    rw [show proj (⊤ : Kernel G n) p = ⊤ from by rw [← rect_top,rectangle_proj]]
  | cons C u ih =>
    rw [tally,site_add (tally_nn ha u) (needle_nn _ (by positivity)),probes_proj]
    refine (join_order _ (ticket_order ha hn p C)).trans ?_
    rw [join_comm,join_comm (Dist.image _ _)]
    exact join_order _ ih

theorem probes_lower (ha : 0 < a) (hn : (n:ℝ) = a+1)
    (u : List (AddSubgroup G)) :
    a * best w 0 (tally a u) ≤ (probes n u).E hsize := by
  have he : (probes n u).E hsize = (probes n u).E (fun L => ∑ i, hsize (proj L i)) := by
    apply eq_on_pos
    intro L h
    obtain ⟨U,rfl⟩ := probes_rect h
    simp [rectangle_size,rectangle_proj]
  rw [he,Dist.sum,best_init w (tally_nn ha _)]
  have he' (i : Fin n) : (site (tally a u)).E hsize ≤
      (probes n u).E (fun L => hsize (proj L i)) := by
    rw [← Dist.image_E (probes n u) (fun L => proj L i)]
    exact (probes_order ha hn u i).size
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => he' i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hn]
  exact mul_le_mul_of_nonneg_right (by linarith) (Dist.nonneg _ hsize_nonneg)

end
end ModuleSAT


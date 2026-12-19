module
public import Occupy.Labelings

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}
variable {e : Ports n d ≃ Ports m k} {G : Graph n m}
open scoped Classical

def graphZ (r : ℕ) (G : Graph n m) :=
  ((univ.filter fun x : Fin n → Bool =>
      ∀ j, (univ.filter (fun i => G i j = true ∧ x i = true)).card = r).card:ℝ)

theorem graphZ_wire {e : Wire A} (h : Simple e) : graphZ r (adj e) = Z A e := by
  refine congrArg (Nat.cast (R:=ℝ)) (congrArg Finset.card ?_)
  ext x
  rw [mem_filter,and_iff_right (mem_univ _),in_sol,in_masks]
  refine forall_congr' fun j => ?_
  have he : pop (deliver e x j) true =
      (univ.filter fun i => adj e i j = true ∧ x i = true).card := by
    refine card_bij (fun i _ => toNode e.symm j i) ?_ (fun _ _ _ _ he => h.reverse j he) ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_,(mem_filter.mp hi).2⟩
      change flipG (adj e) j (toNode e.symm j i) = true
      rw [← reverse_adj,adj_iff]
      exact ⟨_,rfl⟩
    · intro i hi
      obtain ⟨hg,hx⟩ := (mem_filter.mp hi).2
      change flipG (adj e) j i = true at hg
      rw [← reverse_adj,adj_iff] at hg
      obtain ⟨u,rfl⟩ := hg
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  rw [he]

theorem simple_count (A : Batch r s d) (F : Graph A.n A.m → ℝ) :
    ∑ e ∈ simples A, F (adj e) =
      (↑(d.factorial^A.n * (r+s).factorial^A.m:ℕ):ℝ) * ∑ G ∈ graphs A.n A.m d (r+s), F G := by
  have he (e) (h : e ∈ simples A) : adj e ∈ graphs A.n A.m d (r+s) :=
    Simple.graph (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to he (fun e => F (adj e)),mul_sum]
  apply sum_congr rfl
  intro G hG
  rw [← wire_fiber hG,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun e h => congrArg _ (mem_filter.mp h).2

theorem simple_average (A : Batch r s d) (F : Graph A.n A.m → ℝ) :
    av (simples A) (fun e => F (adj e)) = av (graphs A.n A.m d (r+s)) F := by
  have hh := simple_count A (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [av,simple_count,hh,av,mul_div_mul_left _ _ (by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _))
      (Nat.pow_pos (Nat.factorial_pos _))))]

theorem simple_prob (A : Batch r s d) (p : ℝ → Prop) :
    prob (simples A) (fun e => p (Z A e)) =
      prob (graphs A.n A.m d (r+s)) (fun G => p (graphZ r G)) := by
  rw [prob,prob,← simple_average]
  exact av_congr fun e he => by rw [graphZ_wire (A:=A) ((mem_filter.mp he).2)]

theorem graphs_ne (P : Params r s d) :
    ∀ᶠ X in large r s d, (graphs X.n X.m d (r+s)).Nonempty := by
  filter_upwards [many_simple P] with X h
  obtain ⟨e,he⟩ := h
  exact ⟨adj e,Simple.graph (mem_filter.mp he).2⟩

theorem graphs_above (P : Params r s d) (sup : critical r s < d) :
    Tendsto (fun X => prob (graphs X.n X.m d (r+s)) (fun G => 0 < graphZ r G))
      (large r s d) (𝓝 0) := by
  refine (pass_simple P _ (no_solution_high P sup)).congr ?_
  exact fun X => simple_prob X (fun z => 0 < z)

theorem graphs_below (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X => prob (graphs X.n X.m d (r+s)) (fun G => accurate X ε (graphZ r G)))
      (large r s d) (𝓝 1) := by
  have h := (pass_simple P _ (wiring_error P sub hε)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [many_simple P] with X he
  rw [prob_compl he,sub_sub_cancel]
  exact simple_prob X (accurate X ε)
end
end Occupy

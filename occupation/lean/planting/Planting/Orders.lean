module
public import Planting.Forget

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

def orders (r k d : ℕ) :=
  (atTop : Filter ℕ) ⊓ 𝓟 {m | d ∣ m*k ∧ d ∣ m*r}

theorem order_ne (hd : 0 < d) (r k : ℕ) : (orders r k d).NeBot := by
  let f := fun i : ℕ => d*i
  have he : Tendsto f atTop (orders r k d) := by
    refine tendsto_inf.mpr ⟨tendsto_atTop_mono
      (f:=id) (fun i => Nat.le_mul_of_pos_left i hd) tendsto_id,
      tendsto_principal.mpr (Eventually.of_forall ?_)⟩
    exact fun i => ⟨⟨i*k,by unfold f;ring⟩,⟨i*r,by unfold f;ring⟩⟩
  exact he.neBot

theorem along (P : Params r s d) {p : ℕ → ℕ → Prop}
    (h : ∀ᶠ X in large r s d, p X.n X.m) :
    ∀ᶠ m in orders r (r+s) d, p (m*(r+s)/d) m := by
  obtain ⟨M,hM⟩ := large_iff.mp h
  rw [orders,eventually_inf_principal]
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M] with m hm hu hv
  obtain ⟨hk,hr⟩ := hv
  have hs : d ∣ m*s := by rw [Nat.mul_add] at hk; exact (Nat.dvd_add_right hr).mp hk
  let X : Batch r s d := ⟨m*r/d,m*s/d,m,hm,Nat.mul_div_cancel' hr,Nat.mul_div_cancel' hs⟩
  have he : m*(r+s)/d = X.n := by rw [← show d * X.n = m*(r+s) from X.balance,
    Nat.mul_div_cancel_left _ P.hd]
  rw [he]
  exact hM X hu

theorem on_orders (P : Params r s d) (f : ℕ → ℕ → ℝ) {a : ℝ}
    (h : Tendsto (fun X => f X.n X.m) (large r s d) (𝓝 a)) :
    Tendsto (fun m => f (m*(r+s)/d) m) (orders r (r+s) d) (𝓝 a) :=
  tendsto_iff_eventually.mpr fun p hp =>
    along P (p:=fun n m => p (f n m)) (h.eventually hp)

theorem sample (P : Params r s d) :
    ∀ᶠ m in orders r (r+s) d, (families (m*(r+s)/d) m d (r+s)).Nonempty ∧
       0 < av (families (m*(r+s)/d) m d (r+s)) (factors r) := by
  refine along P (p:=fun n m => (families n m d (r+s)).Nonempty ∧
    0 < av (families n m d (r+s)) (factors r)) ?_
  filter_upwards [retained_ne P,(retain_tilt P).eventually (lt_mem_nhds (exp_pos _))]
    with X hx hy
  obtain ⟨e,he⟩ := hx
  obtain ⟨hs,hi⟩ := mem_retained.mp he
  refine ⟨⟨_,pack_mem (mem_matrix.mpr ⟨hs.graph,hi⟩)⟩,?_⟩
  unfold Y at hy
  rw [av_div,lt_div_iff₀ (firstZ_pos X),zero_mul,average_eq] at hy
  exact hy

end
end Occupy.Dual

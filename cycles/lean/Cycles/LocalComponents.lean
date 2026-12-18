module
public import Cycles.Layers

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G H : Graph} {r l k : ℕ} {x : G.net.Node} {y : H.net.Node}
  {R : G.net.Node → H.net.Node → Prop} {A : Finset G.E} {B : Finset H.E}
  {v w : G.V} {v' w' : H.V} {e : G.E} {f : H.E}

def Aligned (R : G.net.Node → H.net.Node → Prop) (A : Finset G.E) (B : Finset H.E) :=
  ∀ ⦃i j⦄, R (G.edge i) (H.edge j) → (i ∈ A ↔ j ∈ B)

theorem endpoints (h : G.net.Iso H.net r x y R) (he : R (G.edge e) (H.edge f))
    (hv : R (G.vertex v) (H.vertex v')) : G.hasEnd e v ↔ H.hasEnd f v' :=
  net_adj.symm.trans ((h.base.moves he hv).trans net_adj)

theorem layer_fwd (h : G.net.Iso H.net r x y R) (hA : Aligned R A B)
    (hv : R (G.vertex v) (H.vertex v')) (hx : Near G.net.adj x l (G.vertex v))
    (hk : l+2*k ≤ r) (hw : Near (G.step A) v k w) :
    ∃ z, R (G.vertex w) (H.vertex z) ∧ Near (H.step B) v' k z := by
  induction hw with
  | self => exact ⟨v',hv,.self _⟩
  | @hop n u z hu e ih =>
    obtain ⟨i,hi,hu',hz⟩ := e
    obtain ⟨t,ht,ht'⟩ := ih (by omega)
    have he := (hx.trans (net_path hu)).trans (hu'.near.symm G.net.adj_symm)
    obtain ⟨j,hj⟩ := h.v_fwd (Network.mem_ball.mpr (he.mono (show _ ≤ r by omega)))
    obtain ⟨b,hb⟩ := h.a_fwd (Network.mem_factors.mpr
      ((he.trans hz.near).mono (show _ ≤ r by omega)))
    exact ⟨b,hb,ht'.hop ⟨j,(hA hj).mp hi,(endpoints h hj ht).mp hu',
      (endpoints h hj hb).mp hz⟩⟩

theorem layer_iff (h : G.net.Iso H.net r x y R) (hA : Aligned R A B)
    (hv : R (G.vertex v) (H.vertex v')) (hx : Near G.net.adj x l (G.vertex v))
    (hk : l+2*k ≤ r) (hw : R (G.vertex w) (H.vertex w')) :
    w ∈ G.layer A v k ↔ w' ∈ H.layer B v' k := by
  rw [mem_layer,mem_layer]
  constructor
  · intro e
    obtain ⟨b,hb,he⟩ := layer_fwd h hA hv hx hk e
    rwa [h.facts.uniq hb hw] at he
  · intro e
    have hy := (h.base.near (show l ≤ r by omega) hv).mp hx
    have hB : Aligned (flip R) B A := fun _ _ he => (hA he).symm
    obtain ⟨b,hb,he⟩ := layer_fwd h.symm hB hv hy hk e
    rwa [h.facts.inj hb hw] at he

theorem layer_card (h : G.net.Iso H.net r x y R) (hA : Aligned R A B)
    (hv : R (G.vertex v) (H.vertex v')) (hx : Near G.net.adj x l (G.vertex v))
    (hk : l+2*k ≤ r) : (G.layer A v k).card = (H.layer B v' k).card := by
  have hy := (h.base.near (show l ≤ r by omega) hv).mp hx
  exact (h.facts.restrict (S' := G.layer A v k) (T' := H.layer B v' k)
    (fun _ e => Network.mem_factors.mpr ((hx.trans (net_path (mem_layer.mp e))).mono hk))
    (fun _ e => Network.mem_factors.mpr ((hy.trans (net_path (mem_layer.mp e))).mono hk))
    (fun hw => layer_iff h hA hv hx hk hw)).card

def charge (G : Graph) (k : ℕ) (A : Finset G.E) (v w : G.V) : ℝ :=
  if w ∈ G.layer A v k then 0 else
    -min 1 (cut k (G.layer A v k).card + cut k (G.layer A w k).card)

theorem charge_eq (hk : 0 < k) (A : Finset G.E) (v w : G.V) :
    G.charge k A v w = if G.conn A v w then 0 else
      -min 1 (cut k (G.comp A v).card + cut k (G.comp A w).card) := by
  rw [charge,← cut_layer hk,← cut_layer hk]
  by_cases h : w ∈ G.layer A v k
  · rw [ite_eq_left h,ite_eq_left (mem_comp.mp (layer_sub _ _ _ h))]
  rw [ite_eq_right h]
  split
  next hc =>
    have hbig : k ≤ (G.comp A v).card := by
      by_contra! h'
      exact h ((layer_size h'.le).symm ▸ mem_comp.mpr hc)
    rw [← hc.comp_eq,cut_zero hk hbig]
    norm_num
  next => rfl

theorem charge_swap (hk : 0 < k) (A : Finset G.E) (v w : G.V) :
    G.charge k A v w = G.charge k A w v := by
  rw [charge_eq hk,charge_eq hk,add_comm]
  have e : G.conn A v w ↔ G.conn A w v := ⟨conn.symm,conn.symm⟩
  simp only [e]

theorem local_diff (hk : 0 < k) (h : G.net.Iso H.net (2*k+1) (G.edge e) (H.edge f) R)
    (hA : Aligned R A B) :
    G.softK k (insert e A) - G.softK k A = H.softK k (insert f B) - H.softK k B := by
  rw [softK_diff,softK_diff,← charge_eq hk,← charge_eq hk]
  have hl := (hasEnd.left e).near
  have hr := (hasEnd.right e).near
  have hlen : 1 + 2*k ≤ 2*k+1 := by omega
  obtain ⟨a,ha⟩ := h.a_fwd (Network.mem_factors.mpr (hl.mono (by omega : 1 ≤ 2*k+1)))
  obtain ⟨b,hb⟩ := h.a_fwd (Network.mem_factors.mpr (hr.mono (by omega : 1 ≤ 2*k+1)))
  have hc : G.charge k A (G.left e) (G.right e) = H.charge k B a b := by
    simp only [charge,layer_iff h hA ha hl hlen hb,layer_card h hA ha hl hlen,
      layer_card h hA hb hr hlen]
  rw [hc]
  have hne : a ≠ b := fun e' => G.loopless e (h.facts.inj (e' ▸ ha) hb)
  rcases (endpoints h h.base.root ha).mp (hasEnd.left e) with rfl|rfl <;>
    rcases (endpoints h h.base.root hb).mp (hasEnd.right e) with rfl|rfl
  · exact (hne rfl).elim
  · rfl
  · exact charge_swap hk _ _ _
  · exact (hne rfl).elim

end
end Cycles.Graph

module

public import Transfer
public import MultiView.ManyPartitions

@[expose] public section

namespace RowLP
open Transfer Finset
noncomputable section

def size (K r : ℕ) := K^(r+1)

theorem size_ge (K r : ℕ) : K ≤ size K r := by
  by_cases hz : K = 0
  · simp [hz]
  rw [size,pow_succ']
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

end
end RowLP

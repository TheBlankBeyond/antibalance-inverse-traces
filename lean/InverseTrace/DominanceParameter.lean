import InverseTrace.RowDominance

open scoped BigOperators

namespace InverseTrace

variable {V : Type*} [Fintype V]

/-- The largest relative off-diagonal absolute row sum, with value zero on the
empty ground set. -/
noncomputable def rowDominance (M : Matrix V V ℝ) : ℝ := by
  classical
  exact (insert 0 (Finset.univ.image fun a : V => (∑ b, Signing.offAbs M a b) / M a a)).max'
    ⟨0, Finset.mem_insert_self _ _⟩

theorem rowDominance_nonneg (M : Matrix V V ℝ) : 0 ≤ rowDominance M := by
  classical
  unfold rowDominance
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

theorem rowDominance_le_iff (M : Matrix V V ℝ) (hM : M.PosDef) (t : ℝ) (ht : 0 ≤ t) :
    rowDominance M ≤ t ↔ ∀ a, ∑ b, Signing.offAbs M a b ≤ t * M a a := by
  classical
  rw [rowDominance, Finset.max'_le_iff]
  constructor
  · intro h a
    exact (div_le_iff₀ hM.diag_pos).mp (h _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  · intro h z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ht
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      exact (div_le_iff₀ hM.diag_pos).mpr (h a)

theorem rowDominance_lt_iff (M : Matrix V V ℝ) (hM : M.PosDef) (t : ℝ) (ht : 0 < t) :
    rowDominance M < t ↔ ∀ a, ∑ b, Signing.offAbs M a b < t * M a a := by
  classical
  rw [rowDominance, Finset.max'_lt_iff]
  constructor
  · intro h a
    exact (div_lt_iff₀ hM.diag_pos).mp (h _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  · intro h z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ht
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      exact (div_lt_iff₀ hM.diag_pos).mpr (h a)

/-- A nonempty positive-definite matrix whose relative row sums all equal `t`
has dominance parameter exactly `t`. -/
theorem rowDominance_eq_of_common_rows [Nonempty V] (M : Matrix V V ℝ) (hM : M.PosDef)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ a, ∑ b, Signing.offAbs M a b = t * M a a) :
    rowDominance M = t := by
  classical
  apply le_antisymm
  · exact (rowDominance_le_iff M hM t ht).mpr (fun a => (h a).le)
  · let a : V := Classical.choice inferInstance
    have hbound := (rowDominance_le_iff M hM _ (rowDominance_nonneg M)).mp le_rfl a
    rw [h a] at hbound
    exact le_of_mul_le_mul_right hbound hM.diag_pos

end InverseTrace

import InverseTrace.Bundle
import InverseTrace.RowDominance

namespace InverseTrace

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Precision of the two hubs and the repeated leaf variables. -/
noncomputable def hubPrecision (t h : ℝ) (N : ℕ) :
    Matrix (Fin 2 ⊕ Fin N) (Fin 2 ⊕ Fin N) ℝ :=
  fromBlocks (of fun i j => if i = j then 1 else t - h)
    (of fun _ _ => h / N) (of fun _ _ => h / N)
    (diagonal fun _ => 2 * h / (t * N))

private theorem hubPrecision_symm (t h : ℝ) (N : ℕ) (i j : Fin 2 ⊕ Fin N) :
    hubPrecision t h N i j = hubPrecision t h N j i := by
  cases i <;> cases j <;> simp [hubPrecision, diagonal_apply, eq_comm]

private theorem hubPrecision_diag_pos {t h : ℝ} {N : ℕ} (ht : 0 < t) (hh : 0 < h)
    (hN : 0 < N) (i : Fin 2 ⊕ Fin N) : 0 < hubPrecision t h N i i := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  cases i with
  | inl i => simp [hubPrecision]
  | inr i => simp only [hubPrecision, fromBlocks_apply₂₂, diagonal_apply_eq]; positivity

private theorem hubPrecision_off_nonneg {t h : ℝ} {N : ℕ} (hh : 0 < h) (hht : h < t / 4)
    (ht : 0 < t) (i j : Fin 2 ⊕ Fin N) : 0 ≤ hubPrecision t h N i j := by
  cases i <;> cases j
  · simp only [hubPrecision, fromBlocks_apply₁₁, of_apply]
    split <;> linarith
  · simp [hubPrecision]; positivity
  · simp [hubPrecision]; positivity
  · simp only [hubPrecision, fromBlocks_apply₂₂, diagonal_apply]
    split <;> positivity

/-- Every row of the actual family has the same absolute dominance ratio. -/
theorem hubPrecision_row_eq {t h : ℝ} {N : ℕ} (ht : 0 < t) (hh : 0 < h)
    (hht : h < t / 4) (hN : 0 < N) (i : Fin 2 ⊕ Fin N) :
    (∑ j, Signing.offAbs (hubPrecision t h N) i j) = t * hubPrecision t h N i i := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hsum : (N : ℝ) * (h / N) = h := by field_simp
  simp_rw [Signing.offAbs, abs_of_nonneg (hubPrecision_off_nonneg hh hht ht _ _)]
  rw [Fintype.sum_sum_type]
  cases i with
  | inl i =>
      fin_cases i <;>
        simp [hubPrecision, Fin.sum_univ_two, hsum]
  | inr i =>
      have heq (j : Fin N) :
          (if Sum.inr i = (Sum.inr j : Fin 2 ⊕ Fin N) then (0 : ℝ) else
            hubPrecision t h N (Sum.inr i) (Sum.inr j)) = 0 := by
        by_cases hij : i = j <;> simp [hubPrecision, hij]
      simp_rw [heq]
      simp [hubPrecision]
      field_simp [ht.ne', hNr]

/-- At each admissible parameter, the actual two-hub precision is SPD. -/
theorem hubPrecision_posDef {t h : ℝ} {N : ℕ} (ht : 0 < t) (hlt : t < 1)
    (hh : 0 < h) (hht : h < t / 4) (hN : 0 < N) : (hubPrecision t h N).PosDef := by
  apply posDef_of_strict_row_dominance _ (hubPrecision_symm t h N)
  intro i
  rw [hubPrecision_row_eq ht hh hht hN i]
  exact mul_lt_of_lt_one_left (hubPrecision_diag_pos ht hh hN i) hlt

/-- The fixed-margin family has precisely `q = t` under the Euclidean norm.
Together with `hubPrecision_row_eq`, this gives the simultaneous constraints. -/
theorem hubPrecision_interaction_eq {t h : ℝ} {N : ℕ} (ht : 0 < t) (hlt : t < 1)
    (hh : 0 < h) (hht : h < t / 4) (hN : 0 < N) : ‖interaction (hubPrecision t h N)‖ = t := by
  let P := hubPrecision t h N
  have hP : P.PosDef := hubPrecision_posDef ht hlt hh hht hN
  have hrow (i : Fin 2 ⊕ Fin N) : (∑ j, if i = j then 0 else |P i j|) = t * P i i := by
    rw [show t * P i i = _ from (hubPrecision_row_eq ht hh hht hN i).symm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [Signing.offAbs, hij, P]
  apply le_antisymm (interaction_norm_le_of_rows hP ht.le (fun i => (hrow i).le))
  let d (i : Fin 2 ⊕ Fin N) := Real.sqrt (P i i)
  let v := WithLp.toLp 2 d
  have hvne : v ≠ 0 := by
    intro heq
    have hz : d (Sum.inl 0) = 0 := congrFun (congrArg WithLp.ofLp heq) (Sum.inl 0)
    exact (Real.sqrt_pos.2 (hP.diag_pos (i := Sum.inl 0))).ne' hz
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hmul : WithLp.toLp 2 (interaction P *ᵥ d) = t • v := by
    apply WithLp.ofLp_injective
    funext i
    change ∑ j, interaction P i j * d j = t * d i
    change (∑ j, interaction P i j * Real.sqrt (P j j)) = t * d i
    simp_rw [interaction_weighted_entry hP]
    have heq (j : Fin 2 ⊕ Fin N) :
        (if i = j then 0 else (Real.sqrt (P i i))⁻¹ * P i j) =
          (Real.sqrt (P i i))⁻¹ * (if i = j then 0 else |P i j|) := by
      have hp : 0 ≤ P i j := hubPrecision_off_nonneg hh hht ht i j
      by_cases hij : i = j <;> simp [hij, abs_of_nonneg hp]
    simp_rw [heq]
    rw [← Finset.mul_sum, hrow]
    have hdi : 0 < d i := Real.sqrt_pos.2 (hP.diag_pos (i := i))
    change (d i)⁻¹ * (t * P i i) = t * d i
    have hsq : P i i = d i * d i := (Real.mul_self_sqrt (hP.diag_pos (i := i)).le).symm
    rw [hsq]
    field_simp [hdi.ne']
  have hb := (interaction P).l2_opNorm_mulVec v
  change ‖WithLp.toLp 2 (interaction P *ᵥ d)‖ ≤ ‖interaction P‖ * ‖v‖ at hb
  rw [hmul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hb
  exact le_of_mul_le_mul_right hb hv

/-- The maximum absolute row-dominance ratio is exactly the fixed parameter. -/
theorem hubPrecision_rowDominance_eq {t h : ℝ} {N : ℕ} (ht : 0 < t) (ht' : t < 1)
    (hh : 0 < h) (hht : h < t / 4) (hN : 0 < N) : rowDominance (hubPrecision t h N) = t := by
  exact rowDominance_eq_of_common_rows _ (hubPrecision_posDef ht ht' hh hht hN) _ ht.le
    (hubPrecision_row_eq ht hh hht hN)

end InverseTrace

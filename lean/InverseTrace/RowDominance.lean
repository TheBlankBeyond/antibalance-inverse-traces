import InverseTrace.SignedExtension
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

namespace InverseTrace

open Signing

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem offAbs_symmetric (M : Matrix V V ℝ) (hM : ∀ i j, M i j = M j i) (i j : V) :
    offAbs M i j = offAbs M j i := by
  classical
  by_cases h : i = j
  · subst j
    rfl
  · simp [offAbs, h, Ne.symm h, hM i j]

/-- A symmetric real matrix with strictly positive absolute row margins is
positive definite. -/
theorem posDef_of_strict_row_dominance (M : Matrix V V ℝ)
    (hM : ∀ i j, M i j = M j i) (hRow : ∀ i, ∑ j, offAbs M i j < M i i) :
    M.PosDef := by
  classical
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa using hM j i
  intro x hx
  let diag (i j : V) := if i = j then 2 * M i i * (x i)^2 else 0
  have per_entry (i j : V) :
      diag i j - offAbs M i j * ((x i)^2 + (x j)^2) ≤ 2 * (x i * (M i j * x j)) := by
    by_cases hij : i = j
    · subst j
      simp [diag, offAbs]
      ring_nf
      exact le_rfl
    · simp only [diag, hij, offAbs, if_false, zero_sub]
      have hamb : 2 * |x i * x j| ≤ (x i)^2 + (x j)^2 := by
        rw [abs_mul]
        nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      have hprod := mul_le_mul_of_nonneg_left hamb (abs_nonneg (M i j))
      have hneg : -(|M i j| * |x i * x j|) ≤ M i j * (x i * x j) := by
        rw [← abs_mul]
        exact neg_abs_le _
      nlinarith only [hprod, hneg]
  have hdiag (i : V) : ∑ j, diag i j = 2 * M i i * (x i)^2 := by
    simp [diag]
  have hswap : (∑ i : V, ∑ j : V, offAbs M i j * (x j)^2) =
      (∑ i : V, ∑ j : V, offAbs M i j * (x i)^2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [offAbs_symmetric M hM j i]
  have hcombine :
      (∑ i : V, ∑ j : V, (diag i j - offAbs M i j * ((x i)^2 + (x j)^2))) =
      ∑ i : V, 2 * (M i i - ∑ j, offAbs M i j) * (x i)^2 := by
    simp only [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag]
    rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    ring
  have hx' : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hx'
  have hpositive : 0 < ∑ i : V, 2 * (M i i - ∑ j, offAbs M i j) * (x i)^2 := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hRow j).le)) (sq_nonneg _)
    · exact ⟨i, Finset.mem_univ _, mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hRow i)))
        (sq_pos_of_ne_zero hi)⟩
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => per_entry i j))
  rw [hcombine] at htot
  have hscaled :
      (∑ i : V, ∑ j : V, 2 * (x i * (M i j * x j))) = 2 * (star x ⬝ᵥ (M *ᵥ x)) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hscaled] at htot
  linarith only [hpositive, htot]

/-- Entrywise real cast of a rational matrix. -/
def ratReal {ι κ : Type*} (P : Matrix ι κ ℚ) : Matrix ι κ ℝ :=
  fun i j => (P i j : ℝ)

omit [Fintype V] in
theorem ratReal_complete (S : Signing V) (U : Set V) (P : Matrix U U ℚ) (δ : ℚ) :
    ratReal (S.complete U P δ) = S.complete U (ratReal P) (δ : ℝ) := by
  classical
  ext i j
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    by_cases hij : i = j <;> by_cases he : S.edge i j <;>
    cases hs : S.positive i j <;>
    simp [ratReal, Signing.complete, Signing.exterior, hi, hj, hij, he, hs]

/-- Given a smaller rational signed block with row ratio below the target, it
admits rational completion with exact whole support and the same principal entries.
The resulting real matrix is positive definite and has every row ratio below the
target and one. -/
theorem rational_exterior_completion (S : Signing V) (U : Set V) [Fintype U]
    (P : Matrix U U ℚ) (hR : (S.on U).Realizes P) (hSymm : ∀ a b, P a b = P b a)
    (hDiag : ∀ a, 1 ≤ P a a) (scale η : ℝ)
    (hscale : 0 ≤ scale) (hMargin : scale < min 1 η)
    (hRows : ∀ a, ∑ b, offAbs (ratReal P) a b ≤ scale * ratReal P a a) :
    ∃ M : Matrix V V ℚ, S.Realizes M ∧ (ratReal M).PosDef ∧
      (∀ i, ∑ j, offAbs (ratReal M) i j < min 1 η * ratReal M i i) ∧
      (∀ (i j : V) (hi : i ∈ U) (hj : j ∈ U), M i j = P ⟨i, hi⟩ ⟨j, hj⟩) := by
  classical
  let c : ℝ := Fintype.card V
  have hc : 0 < c + 1 := by dsimp [c]; positivity
  have hδpos : 0 < (min 1 η - scale) / (c + 1) := div_pos (sub_pos.mpr hMargin) hc
  obtain ⟨δ, hδ, hδbound⟩ := exists_rat_btwn hδpos
  let M : Matrix V V ℚ := S.complete U P δ
  have hδq : 0 < δ := by exact_mod_cast hδ
  have hDReal (i : U) : 1 ≤ ratReal P i i := by
    change 1 ≤ (P i i : ℝ)
    exact_mod_cast hDiag i
  have hBound := S.complete_rows_le U (ratReal P) (δ : ℝ) scale hδ.le hscale hDReal hRows
  have hEq : ratReal M = S.complete U (ratReal P) (δ : ℝ) := ratReal_complete S U P δ
  have hPositive (i : V) : 0 < ratReal M i i := by
    rw [hEq]
    by_cases hi : i ∈ U
    · rw [S.complete_interior U (ratReal P) (δ : ℝ) hi hi]
      exact zero_lt_one.trans_le (hDReal _)
    · simp [Signing.complete, Signing.exterior, hi]
  have htight : scale + c * (δ : ℝ) < min 1 η := by
    have hm := (lt_div_iff₀ hc).mp hδbound
    linarith only [hm, hδ]
  have hStrict (i : V) : ∑ j, offAbs (ratReal M) i j < min 1 η * ratReal M i i := by
    refine (show ∑ j, offAbs (ratReal M) i j ≤ (scale + c * (δ : ℝ)) * ratReal M i i by
      simpa only [hEq] using hBound i).trans_lt ?_
    exact mul_lt_mul_of_pos_right htight (hPositive i)
  have hStrictOne (i : V) : ∑ j, offAbs (ratReal M) i j < ratReal M i i := by
    apply (hStrict i).trans_le
    simpa using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) η) (hPositive i).le
  have hSymReal : ∀ i j, ratReal M i j = ratReal M j i := by
    intro i j
    have hs := S.complete_symmetric U P δ hSymm i j
    exact congrArg (fun p : ℚ => (p : ℝ)) hs
  refine ⟨M, S.complete_realizes U P δ hδq hR,
    posDef_of_strict_row_dominance _ hSymReal hStrictOne, hStrict, ?_⟩
  intro i j hi hj
  exact S.complete_interior U P δ hi hj

end InverseTrace

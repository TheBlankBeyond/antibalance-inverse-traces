import InverseTrace.Spectral
import InverseTrace.DominanceParameter
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef

namespace InverseTrace

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- The zero-diagonal interaction obtained from the diagonal of a precision matrix. -/
noncomputable def interaction (P : Matrix n n ℝ) : Matrix n n ℝ :=
  let S := diagonal (fun i => (Real.sqrt (P i i))⁻¹)
  S * P * S - 1

theorem interaction_diag {P : Matrix n n ℝ} (hP : P.PosDef) (i : n) :
    interaction P i i = 0 := by
  have hs : 0 < Real.sqrt (P i i) := Real.sqrt_pos.2 (hP.diag_pos (i := i))
  simp only [interaction, Matrix.sub_apply, Matrix.one_apply_eq, mul_diagonal, diagonal_mul]
  field_simp
  nlinarith [Real.sq_sqrt (hP.diag_pos (i := i)).le]

theorem interaction_hermitian {P : Matrix n n ℝ} (hP : P.PosDef) :
    (interaction P).IsHermitian := by
  let S := diagonal (fun i => (Real.sqrt (P i i))⁻¹)
  have hS : Sᴴ = S := by simp [S]
  change (S * P * S - 1)ᴴ = S * P * S - 1
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
    hS, hP.isHermitian.eq, mul_assoc]

theorem interaction_submatrix (P : Matrix n n ℝ) (e : k ↪ n) :
    interaction (P.submatrix e e) = (interaction P).submatrix e e := by
  ext i j
  simp only [interaction, Matrix.sub_apply, Matrix.submatrix_apply, mul_diagonal, diagonal_mul]
  by_cases hij : i = j
  · subst j; simp
  · simp [one_apply_ne hij, one_apply_ne (e.injective.ne hij)]

/-- Unnormalizing a column of the interaction gives the corresponding row
entry scaled by the square root of the diagonal at the row index. -/
theorem interaction_weighted_entry {P : Matrix n n ℝ} (hP : P.PosDef) (i j : n) :
    interaction P i j * Real.sqrt (P j j) =
      if i = j then 0 else (Real.sqrt (P i i))⁻¹ * P i j := by
  by_cases hij : i = j
  · subst j; simp [interaction_diag hP]
  · have hj := (Real.sqrt_pos.2 (hP.diag_pos (i := j))).ne'
    simp only [hij, if_false, interaction, Matrix.sub_apply, mul_diagonal,
      diagonal_mul, one_apply_ne hij, sub_zero, mul_assoc, inv_mul_cancel₀ hj, mul_one]

/-- An absolute row bound of the original precision matrix bounds the norm
of its diagonally normalized interaction. -/
theorem interaction_norm_le_of_rows {P : Matrix n n ℝ} (hP : P.PosDef)
    {s : ℝ} (hs : 0 ≤ s)
    (hrow : ∀ i, (∑ j, if i = j then 0 else |P i j|) ≤ s * P i i) :
    ‖interaction P‖ ≤ s := by
  let d (i : n) := Real.sqrt (P i i)
  have hd (i : n) : 0 < d i := Real.sqrt_pos.2 (hP.diag_pos (i := i))
  apply norm_le_of_weighted_rows (interaction_hermitian hP) hs d hd
  intro i
  have heq (j : n) : |interaction P i j| * d j = (d i)⁻¹ * (if i = j then 0 else |P i j|) := by
    rw [← abs_of_pos (hd j), ← abs_mul]
    change |interaction P i j * Real.sqrt (P j j)| = _
    rw [interaction_weighted_entry hP]
    split
    · simp
    · rw [abs_mul, abs_inv]
      change |d i|⁻¹ * |P i j| = _
      rw [abs_of_pos (hd i)]
  simp_rw [heq]
  rw [← Finset.mul_sum]
  calc
    (d i)⁻¹ * (∑ j, if i = j then 0 else |P i j|) ≤ (d i)⁻¹ * (s * P i i) :=
      mul_le_mul_of_nonneg_left (hrow i) (inv_nonneg.mpr (hd i).le)
    _ = s * d i := by
      have hsq : P i i = d i * d i := by dsimp [d]; rw [Real.mul_self_sqrt (hP.diag_pos (i := i)).le]
      rw [hsq]
      field_simp [(hd i).ne']

/-- The row-dominance parameter bounds the Euclidean interaction norm. -/
theorem interaction_norm_le_rowDominance {P : Matrix n n ℝ} (hP : P.PosDef) :
    ‖interaction P‖ ≤ rowDominance P := by
  have hnonneg := rowDominance_nonneg P
  apply interaction_norm_le_of_rows hP hnonneg
  intro i
  have hsum : (∑ j, if i = j then 0 else |P i j|) = ∑ j, Signing.offAbs P i j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [Signing.offAbs, hij]
  rw [hsum]
  exact (rowDominance_le_iff P hP _ hnonneg).1 le_rfl i

private theorem inverse_normalization {P : Matrix n n ℝ} (hP : P.PosDef) :
    let S := diagonal (fun i => (Real.sqrt (P i i))⁻¹)
    P⁻¹ = S * ((1 : Matrix n n ℝ) + interaction P)⁻¹ * S := by
  let d (i : n) := Real.sqrt (P i i)
  let D := diagonal d
  let S := diagonal (fun i => (d i)⁻¹)
  change P⁻¹ = S * ((1 : Matrix n n ℝ) + interaction P)⁻¹ * S
  have hSD : S * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hP.diag_pos (i := i))).ne'
  have hDS : D * S = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hP.diag_pos (i := i))).ne'
  have hS : IsUnit S := IsUnit.of_mul_eq_one D hSD
  have hSPD : IsUnit (S * P * S) := (hS.mul hP.isUnit).mul hS
  have haux : (1 : Matrix n n ℝ) + interaction P = S * P * S := by
    change 1 + (S * P * S - 1) = S * P * S
    abel
  rw [haux]
  apply Matrix.inv_eq_right_inv
  calc
    P * (S * (S * P * S)⁻¹ * S) = D * ((S * P * S) * (S * P * S)⁻¹) * S := by
      calc
        P * (S * (S * P * S)⁻¹ * S) = (D * S * P * S) * (S * P * S)⁻¹ * S := by
          rw [hDS, one_mul]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSPD), mul_one, hDS]

/-- The residual inverse precision dominates its diagonal in the original coordinates. -/
theorem inverse_precision_diagonal_bound {P : Matrix n n ℝ} (hP : P.PosDef)
    {q : ℝ} (hq : ‖interaction P‖ ≤ q) (hqlt : q < 1) :
    (P⁻¹ - (1 - q) • diagonal (diag P⁻¹)).PosSemidef := by
  let d (i : n) := (Real.sqrt (P i i))⁻¹
  let S := diagonal d
  let W := ((1 : Matrix n n ℝ) + interaction P)⁻¹
  have hs : Sᴴ = S := by simp [S]
  have hw : P⁻¹ = S * W * S := inverse_normalization hP
  have hdg : S * diagonal (diag W) * S = diagonal (diag P⁻¹) := by
    rw [hw, show S = diagonal d by rfl, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [diag, diagonal_mul, mul_diagonal]
  have h := (normalized_residual_bound (interaction_hermitian hP) (interaction_diag hP) hq hqlt)
  change (W - (1 - q) • diagonal (diag W)).PosSemidef at h
  have h := h.conjTranspose_mul_mul_same S
  rwa [hs, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hw, hdg] at h

private theorem inverse_order {A B : Matrix k k ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hab : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  letI := Matrix.invertibleOfIsUnitDet B ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
  letI := Matrix.invertibleOfIsUnitDet A⁻¹ ((Matrix.isUnit_iff_isUnit_det _).mp hA.inv.isUnit)
  have hschur : (B - (1 : Matrix k k ℝ) * (A⁻¹)⁻¹ * (1 : Matrix k k ℝ)ᴴ).PosSemidef := by
    simpa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)] using hab
  have hBblock := (Matrix.PosDef.fromBlocks₂₂ B (1 : Matrix k k ℝ) hA.inv).2 hschur
  have hAblock := (Matrix.PosDef.fromBlocks₁₁ (1 : Matrix k k ℝ) A⁻¹ hB).1 hBblock
  simpa using hAblock

private theorem diagonal_inverse_gap {H : Matrix k k ℝ} (hH : H.PosDef) {c : ℝ}
    (hc : 0 < c) (h : (H - c • diagonal (diag H)).PosSemidef) :
    ((diagonal (diag H))⁻¹ - c • H⁻¹).PosSemidef := by
  let J := diagonal (diag H)
  have hJ : J.PosDef := Matrix.PosDef.diagonal (fun i => hH.diag_pos (i := i))
  have hinv := inverse_order (hJ.smul hc) hH h
  letI : Invertible c := invertibleOfNonzero hc.ne'
  have hd : (c • J)⁻¹ = c⁻¹ • J⁻¹ := by
    rw [Matrix.inv_smul _ c ((Matrix.isUnit_iff_isUnit_det _).mp hJ.isUnit), invOf_eq_inv]
  rw [hd] at hinv
  have hcps := hinv.smul hc.le
  rwa [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hcps

omit [DecidableEq n] in
private theorem diagonal_inverse_gap_trace (H : Matrix k k ℝ) (c : ℝ) (Z : Matrix k n ℝ) :
    trace (Zᴴ * ((diagonal (diag H))⁻¹ - c • H⁻¹) * Z) =
      trace ((diagonal (diag H))⁻¹ * (Z * Zᴴ)) - c * trace (H⁻¹ * (Z * Zᴴ)) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Zᴴ, Matrix.mul_assoc, sub_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul]; rfl

omit [DecidableEq n] in
/-- If the selected covariance dominates its scaled diagonal, the trace test
holds for every rectangular Gram factor, including the full-response factor. -/
theorem bundle_trace_bound {H : Matrix k k ℝ} (hH : H.PosDef) {c : ℝ}
    (hc : 0 < c) (h : (H - c • diagonal (diag H)).PosSemidef) (Z : Matrix k n ℝ) :
    c * trace (H⁻¹ * (Z * Zᴴ)) ≤ trace ((diagonal (diag H))⁻¹ * (Z * Zᴴ)) := by
  have htrace := ((diagonal_inverse_gap hH hc h).conjTranspose_mul_mul_same Z).trace_nonneg
  rw [diagonal_inverse_gap_trace] at htrace
  exact sub_nonneg.mp htrace

omit [DecidableEq n] in
/-- The trace comparison is strict below coefficient one when the selected
covariance occurs among the columns of the response factor. -/
theorem bundle_trace_bound_strict [Nonempty k] {H : Matrix k k ℝ} (hH : H.PosDef) {c : ℝ}
    (hc : 0 < c) (hc' : c < 1) (h : (H - c • diagonal (diag H)).PosSemidef)
    (Z : Matrix k n ℝ) (E : Matrix n k ℝ) (hZE : Z * E = H) :
    c * trace (H⁻¹ * (Z * Zᴴ)) < trace ((diagonal (diag H))⁻¹ * (Z * Zᴴ)) := by
  let J := diagonal (diag H)
  let X := J⁻¹ - c • H⁻¹
  have hJ : J.PosDef := Matrix.PosDef.diagonal (fun i => hH.diag_pos (i := i))
  have hHdet := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hJdet := (Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit
  have hX : X.PosSemidef := diagonal_inverse_gap hH hc h
  have hXne : X ≠ 0 := by
    intro h0
    have heq : J⁻¹ = c • H⁻¹ := sub_eq_zero.mp h0
    have hcancel := congrArg (fun M : Matrix k k ℝ => J * M * H) heq
    change J * J⁻¹ * H = J * (c • H⁻¹) * H at hcancel
    rw [Matrix.mul_nonsing_inv J hJdet, one_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_assoc, Matrix.nonsing_inv_mul H hHdet, mul_one] at hcancel
    let i : k := Classical.choice inferInstance
    have hi := congrFun (congrFun hcancel i) i
    simp only [J, smul_apply, smul_eq_mul, diagonal_apply_eq, diag_apply] at hi
    nlinarith [mul_pos (sub_pos.mpr hc') (hH.diag_pos (i := i))]
  have hgram := hX.conjTranspose_mul_mul_same Z
  have hgram_ne : Zᴴ * X * Z ≠ 0 := by
    intro h0
    have hcompress := congrArg (fun M : Matrix n n ℝ => Eᴴ * M * E) h0
    change Eᴴ * (Zᴴ * X * Z) * E = Eᴴ * 0 * E at hcompress
    have hcollapse : Eᴴ * (Zᴴ * X * Z) * E = Hᴴ * X * H := by
      rw [← hZE, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hcollapse, hH.isHermitian.eq, Matrix.mul_zero, Matrix.zero_mul] at hcompress
    apply hXne
    calc
      X = H⁻¹ * (H * X * H) * H⁻¹ := by
        symm
        rw [← mul_assoc H⁻¹ (H * X) H, ← mul_assoc H⁻¹ H X,
          Matrix.nonsing_inv_mul H hHdet, one_mul, mul_assoc, Matrix.mul_nonsing_inv H hHdet, mul_one]
      _ = 0 := by simp [hcompress]
  have htrace := lt_of_le_of_ne hgram.trace_nonneg (Ne.symm ((not_congr hgram.trace_eq_zero_iff).2 hgram_ne))
  rw [diagonal_inverse_gap_trace] at htrace
  exact sub_pos.mp htrace

private theorem residual_covariance_diagonal_bound {P : Matrix n n ℝ} (hP : P.PosDef)
    {q : ℝ} (hq : ‖interaction P‖ ≤ q) (hqlt : q < 1)
    {m : Type*} [Fintype m] [DecidableEq m] (e : k ↪ n) (a : m ↪ k) :
    let Q := P.submatrix e e
    let H := Q⁻¹.submatrix a a
    (H - (1 - q) • diagonal (diag H)).PosSemidef := by
  let Q := P.submatrix e e
  let H := Q⁻¹.submatrix a a
  have hQ := hP.submatrix e.injective
  have hnorm : ‖interaction Q‖ ≤ q := by
    rw [interaction_submatrix]
    exact principal_norm_le (interaction_hermitian hP) hq e
  have h := (inverse_precision_diagonal_bound hQ hnorm hqlt).submatrix a
  have hd : (diagonal (diag Q⁻¹)).submatrix a a = diagonal (diag H) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [H, Matrix.submatrix_apply]
    · simp [Matrix.submatrix_apply, hij, a.injective.ne hij]
  change (H - (1 - q) • (diagonal (diag Q⁻¹)).submatrix a a).PosSemidef at h
  rwa [hd] at h

/-- The normalized precision estimate applies to every residual principal block
and every selection inside it, using the full residual covariance Gram factor. -/
theorem residual_bundle_trace_bound {P : Matrix n n ℝ} (hP : P.PosDef)
    {q : ℝ} (hq : ‖interaction P‖ ≤ q) (hqlt : q < 1)
    {m : Type*} [Fintype m] [DecidableEq m] (e : k ↪ n) (a : m ↪ k) :
    let Q := P.submatrix e e
    let H := Q⁻¹.submatrix a a
    let Z := Q⁻¹.submatrix a (id : k → k)
    (1 - q) * trace (H⁻¹ * (Z * Zᴴ)) ≤ trace ((diagonal (diag H))⁻¹ * (Z * Zᴴ)) := by
  exact bundle_trace_bound ((hP.submatrix e.injective).inv.submatrix a.injective) (sub_pos.mpr hqlt)
    (residual_covariance_diagonal_bound hP hq hqlt e a) _

theorem residual_bundle_trace_bound_strict {P : Matrix n n ℝ} (hP : P.PosDef)
    {q : ℝ} (hq : ‖interaction P‖ ≤ q) (hqpos : 0 < q) (hqlt : q < 1)
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] (e : k ↪ n) (a : m ↪ k) :
    let Q := P.submatrix e e
    let H := Q⁻¹.submatrix a a
    let Z := Q⁻¹.submatrix a (id : k → k)
    (1 - q) * trace (H⁻¹ * (Z * Zᴴ)) < trace ((diagonal (diag H))⁻¹ * (Z * Zᴴ)) := by
  let Q := P.submatrix e e
  let Z := Q⁻¹.submatrix a (id : k → k)
  let E := (1 : Matrix k k ℝ).submatrix (Equiv.refl k) a
  have hZE : Z * E = Q⁻¹.submatrix a a := by
    unfold E
    rw [Matrix.mul_submatrix_one]
    rfl
  exact bundle_trace_bound_strict ((hP.submatrix e.injective).inv.submatrix a.injective)
    (sub_pos.mpr hqlt) (by linarith) (residual_covariance_diagonal_bound hP hq hqlt e a) Z E hZE

/-- Schur elimination in covariance coordinates gives the inverse of the
complementary principal precision block. -/
theorem covariance_schur_complement {C : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hC : C.PosDef) :
    let H := C.toBlocks₁₁
    let K := C.toBlocks₁₂
    let J := C.toBlocks₂₁
    let D := C.toBlocks₂₂
    (C⁻¹.toBlocks₂₂)⁻¹ = D - J * H⁻¹ * K := by
  let H := C.toBlocks₁₁
  let K := C.toBlocks₁₂
  let J := C.toBlocks₂₁
  let D := C.toBlocks₂₂
  have hf : fromBlocks H K J D = C := Matrix.fromBlocks_toBlocks C
  have hH : H.PosDef := hC.submatrix Sum.inl_injective
  letI := Matrix.invertibleOfIsUnitDet H ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  have hInv : IsUnit (fromBlocks H K J D) := hf ▸ hC.isUnit
  letI := Matrix.invertibleOfIsUnitDet (fromBlocks H K J D)
    ((Matrix.isUnit_iff_isUnit_det _).mp hInv)
  letI := Matrix.invertibleOfFromBlocks₁₁Invertible H K J D
  have hb := Matrix.invOf_fromBlocks₁₁_eq H K J D
  simp only [invOf_eq_nonsing_inv] at hb
  have hb' := congrArg Matrix.toBlocks₂₂ hb
  rw [hf, Matrix.toBlocks_fromBlocks₂₂] at hb'
  change (C⁻¹.toBlocks₂₂)⁻¹ = D - J * H⁻¹ * K
  rw [hb', Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_det_of_invertible (A := D - J * H⁻¹ * K))]

/-- Any nonempty selected block removes strictly positive total variance. -/
theorem covariance_bundle_positive [Nonempty k] {C : Matrix (k ⊕ n) (k ⊕ n) ℝ}
    (hC : C.PosDef) : 0 < trace C - trace (C⁻¹.toBlocks₂₂)⁻¹ := by
  let H := C.toBlocks₁₁
  let K := C.toBlocks₁₂
  let J := C.toBlocks₂₁
  let D := C.toBlocks₂₂
  have hsplit : trace C = trace H + trace D := by
    simp [Matrix.trace, Matrix.diag, H, D, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Fintype.sum_sum_type]
  have hJ : J = Kᴴ := by
    ext i j
    exact (congrFun (congrFun hC.isHermitian.eq (Sum.inr i)) (Sum.inl j)).symm
  have hH : H.PosDef := hC.submatrix Sum.inl_injective
  have hSchur := covariance_schur_complement hC
  change (C⁻¹.toBlocks₂₂)⁻¹ = D - J * H⁻¹ * K at hSchur
  rw [hsplit, hSchur, hJ, Matrix.trace_sub]
  linarith [hH.trace_pos, (hH.inv.posSemidef.conjTranspose_mul_mul_same K).trace_nonneg]

/-- The actual decrement of inverse traces for a selected block, in covariance coordinates. -/
theorem covariance_bundle_identity {C : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hC : C.PosDef) :
    let H := C.toBlocks₁₁
    let Z := C.submatrix Sum.inl (id : k ⊕ n → k ⊕ n)
    trace C - trace (C⁻¹.toBlocks₂₂)⁻¹ = trace (H⁻¹ * (Z * Zᴴ)) := by
  let H := C.toBlocks₁₁
  let K := C.toBlocks₁₂
  let J := C.toBlocks₂₁
  let D := C.toBlocks₂₂
  let Z := C.submatrix Sum.inl (id : k ⊕ n → k ⊕ n)
  have hsplit : trace C = trace H + trace D := by
    simp [Matrix.trace, Matrix.diag, H, D, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Fintype.sum_sum_type]
  have hGram : Z * Zᴴ = (C * C).toBlocks₁₁ := by
    have hSymm (i j : k ⊕ n) : star (C i j) = C j i := congrFun (congrFun hC.isHermitian.eq j) i
    ext i j
    simp only [Z, Matrix.mul_apply, conjTranspose_apply, Matrix.toBlocks₁₁,
      Matrix.submatrix_apply, Matrix.of_apply, id_eq, hSymm]
  have hblock : (C * C).toBlocks₁₁ = H * H + K * J := by
    have hf : fromBlocks H K J D = C := Matrix.fromBlocks_toBlocks C
    rw [← hf, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
  have hH : H.PosDef := hC.submatrix Sum.inl_injective
  have hinv := Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  change trace C - trace (C⁻¹.toBlocks₂₂)⁻¹ = trace (H⁻¹ * (Z * Zᴴ))
  have hSchur := covariance_schur_complement hC
  change (C⁻¹.toBlocks₂₂)⁻¹ = D - J * H⁻¹ * K at hSchur
  rw [hsplit, hSchur, Matrix.trace_sub, hGram, hblock, mul_add, Matrix.trace_add]
  rw [← mul_assoc, hinv, one_mul, Matrix.mul_assoc J, Matrix.trace_mul_comm J,
    ← Matrix.mul_assoc H⁻¹]
  ring

end InverseTrace

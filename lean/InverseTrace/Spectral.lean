import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InverseTrace

open Matrix Unitary
open scoped Matrix.Norms.L2Operator

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- The two scalar inequalities underlying the resolvent bounds. -/
theorem reciprocal_secant {q r : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hr₁ : -q ≤ r) (hr₂ : r ≤ q) :
    (1 + q)⁻¹ ≤ (1 + r)⁻¹ ∧
      (1 + r)⁻¹ ≤ (1 - q ^ 2)⁻¹ * (1 - r) := by
  have hp : 0 < 1 + r := by linarith
  have hpq : 0 < 1 + q := by linarith
  have hden : 0 < 1 - q ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 - q by linarith) hpq]
  refine ⟨?_, ?_⟩
  · rw [← one_div, ← one_div]
    exact (div_le_div_iff₀ hpq hp).2 (by linarith)
  rw [← div_eq_inv_mul, ← one_div]
  apply (div_le_div_iff₀ hp hden).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hr₂) (show 0 ≤ q + r by linarith)]

private theorem conjDiagonal_psd (U : unitary (Matrix n n ℝ)) (d : n → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    (conjStarAlgAut ℝ _ U (diagonal d)).PosSemidef := by
  rw [conjStarAlgAut_apply]
  exact (Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same (U : Matrix n n ℝ)

private theorem eigen_abs_le_norm {R : Matrix n n ℝ} (hR : R.IsHermitian) (i : n) :
    |hR.eigenvalues i| ≤ ‖R‖ := by
  let v := hR.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hR.eigenvectorBasis.orthonormal.1 i
  have hmul : WithLp.toLp 2 (R *ᵥ (⇑v)) = (hR.eigenvalues i) • v := by
    apply WithLp.ofLp_injective
    simpa [v] using hR.mulVec_eigenvectorBasis i
  have hop := R.l2_opNorm_mulVec v
  change ‖WithLp.toLp 2 (R *ᵥ (⇑v))‖ ≤ ‖R‖ * ‖v‖ at hop
  rw [hmul, norm_smul, hv, mul_one, mul_one, Real.norm_eq_abs] at hop
  exact hop

/-- The Euclidean operator norm gives the Hermitian eigenvalue enclosure. -/
theorem norm_encloses_eigenvalues {R : Matrix n n ℝ} (hR : R.IsHermitian) (i : n) :
    -‖R‖ ≤ hR.eigenvalues i ∧ hR.eigenvalues i ≤ ‖R‖ :=
  abs_le.mp (eigen_abs_le_norm hR i)

omit [Fintype n] in
theorem diagonal_sub_eq (a b : n → ℝ) :
    diagonal a - diagonal b = diagonal (fun i => a i - b i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [diagonal_apply_ne _ hij]

omit [Fintype n] in
theorem diagonal_smul_eq (c : ℝ) (a : n → ℝ) :
    c • diagonal a = diagonal (fun i => c * a i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [diagonal_apply_ne _ hij]

/-- Actual matrix resolvent bounds, with a selectable upper bound on the L2 norm. -/
theorem resolvent_order {R : Matrix n n ℝ} (hR : R.IsHermitian)
    {q : ℝ} (hq : ‖R‖ ≤ q) (hq' : q < 1) :
    (((1 : Matrix n n ℝ) + R)⁻¹ - (1 + q)⁻¹ • (1 : Matrix n n ℝ)).PosSemidef ∧
      ((1 - q ^ 2)⁻¹ • ((1 : Matrix n n ℝ) - R) -
        ((1 : Matrix n n ℝ) + R)⁻¹).PosSemidef := by
  let eig := hR.eigenvalues
  let U := hR.eigenvectorUnitary
  let φ := conjStarAlgAut ℝ (Matrix n n ℝ) U
  have hRφ : R = φ (diagonal eig) := by
    simpa [φ, U, eig] using hR.spectral_theorem
  have hplus : (1 : Matrix n n ℝ) + R = φ (diagonal (fun i => 1 + eig i)) := by
    rw [hRφ, ← map_one φ, ← map_add]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [one_apply_ne h, diagonal_apply_ne _ h]
  have hval (i : n) : -q ≤ eig i ∧ eig i ≤ q := by
    have hz := norm_encloses_eigenvalues hR i
    dsimp [eig]
    exact ⟨by linarith [hz.1], hz.2.trans hq⟩
  have hinv : ((1 : Matrix n n ℝ) + R)⁻¹ =
      φ (diagonal (fun i => (1 + eig i)⁻¹)) := by
    apply Matrix.inv_eq_right_inv
    rw [hplus, ← map_mul, diagonal_mul_diagonal, ← map_one φ]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j
      have hp : 0 < 1 + eig i := by linarith [(hval i).1]
      simp [hp.ne']
    · simp [one_apply_ne h, diagonal_apply_ne _ h]
  have hone (c : ℝ) : c • (1 : Matrix n n ℝ) = φ (diagonal (fun _ => c)) := by
    rw [← map_one φ, ← map_smul, ← diagonal_one, diagonal_smul_eq]
    simp
  have hminus : (1 : Matrix n n ℝ) - R = φ (diagonal (fun i => 1 - eig i)) := by
    rw [hRφ, ← map_one φ, ← map_sub, ← diagonal_one, diagonal_sub_eq]
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
  constructor
  · rw [hinv, hone, ← map_sub, diagonal_sub_eq]
    exact conjDiagonal_psd U _ (fun i => sub_nonneg.mpr
      (reciprocal_secant hq0 hq' (hval i).1 (hval i).2).1)
  · rw [hminus, hinv, ← map_smul, ← map_sub, diagonal_smul_eq, diagonal_sub_eq]
    exact conjDiagonal_psd U _ (fun i => sub_nonneg.mpr
      (reciprocal_secant hq0 hq' (hval i).1 (hval i).2).2)

/-- The normalized inverse covariance dominates its own diagonal, even after restriction.
The conclusion is the diagonal-congruence form of the correlation bound. -/
theorem normalized_residual_bound {R : Matrix n n ℝ} (hR : R.IsHermitian)
    (hz : ∀ i, R i i = 0) {q : ℝ} (hq : ‖R‖ ≤ q) (hq' : q < 1) :
    let W := ((1 : Matrix n n ℝ) + R)⁻¹
    (W - (1 - q) • diagonal (Matrix.diag W)).PosSemidef := by
  dsimp only
  let W := ((1 : Matrix n n ℝ) + R)⁻¹
  obtain ⟨hl, hu⟩ := resolvent_order hR hq hq'
  have hd (i : n) : W i i ≤ (1 - q ^ 2)⁻¹ := by
    have hi := hu.diag_nonneg (i := i)
    dsimp [W]
    simpa [hz i, sub_nonneg] using hi
  have hpq : 0 < 1 + q := by linarith [(norm_nonneg R).trans hq]
  have hp : 0 < 1 - q := by linarith
  have hidentity : (1 - q) * (1 - q ^ 2)⁻¹ = (1 + q)⁻¹ := by
    have hd : 1 - q ^ 2 ≠ 0 := by nlinarith [mul_pos hp hpq]
    field_simp
    ring
  have hdiag : ((1 + q)⁻¹ • (1 : Matrix n n ℝ) -
      (1 - q) • diagonal (Matrix.diag W)).PosSemidef := by
    rw [← diagonal_one, diagonal_smul_eq, diagonal_smul_eq, diagonal_sub_eq]
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply, Matrix.diag_apply, mul_one, sub_nonneg]
    rw [← hidentity]
    exact mul_le_mul_of_nonneg_left (hd i) hp.le
  have hsum := hl.add hdiag
  change (W - (1 + q)⁻¹ • (1 : Matrix n n ℝ) +
    ((1 + q)⁻¹ • (1 : Matrix n n ℝ) - (1 - q) • diagonal (Matrix.diag W))).PosSemidef
      at hsum
  simpa only [sub_add_sub_cancel] using hsum

private theorem unitary_norm_le_one (U : unitary (Matrix n n ℝ)) :
    ‖(U : Matrix n n ℝ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (U : Matrix n n ℝ)
  rw [show (U : Matrix n n ℝ)ᴴ * (U : Matrix n n ℝ) = 1 from U.property.1] at h
  have hOne : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    simp
  nlinarith [norm_nonneg (U : Matrix n n ℝ), hOne]

/-- An eigenvalue enclosure bounds the actual Euclidean operator norm. -/
theorem norm_le_of_eigenvalue_enclosure {R : Matrix n n ℝ} (hR : R.IsHermitian)
    {q : ℝ} (hq : 0 ≤ q) (h : ∀ i, |hR.eigenvalues i| ≤ q) : ‖R‖ ≤ q := by
  let U := hR.eigenvectorUnitary
  let E : Matrix n n ℝ := diagonal hR.eigenvalues
  have hR' : R = (U : Matrix n n ℝ) * E * (U : Matrix n n ℝ)ᴴ := by
    simpa [U, E] using hR.spectral_theorem
  have hE : ‖E‖ ≤ q := by
    rw [show E = diagonal hR.eigenvalues by rfl, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hq]
    simpa [Real.norm_eq_abs] using h
  calc
    ‖R‖ ≤ ‖(U : Matrix n n ℝ) * E‖ * ‖(U : Matrix n n ℝ)ᴴ‖ := by rw [hR']; exact norm_mul_le _ _
    _ ≤ (‖(U : Matrix n n ℝ)‖ * ‖E‖) * ‖(U : Matrix n n ℝ)ᴴ‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * q) * 1 := by
      rw [l2_opNorm_conjTranspose]
      gcongr
      · exact unitary_norm_le_one U
      · exact unitary_norm_le_one U
    _ = q := by ring

theorem psd_interval_of_norm {R : Matrix n n ℝ} (hR : R.IsHermitian)
    {q : ℝ} (hq : ‖R‖ ≤ q) :
    (q • (1 : Matrix n n ℝ) - R).PosSemidef ∧
      (q • (1 : Matrix n n ℝ) + R).PosSemidef := by
  let U := hR.eigenvectorUnitary
  let φ := conjStarAlgAut ℝ (Matrix n n ℝ) U
  have hR' : R = φ (diagonal hR.eigenvalues) := by simpa [φ,U] using hR.spectral_theorem
  have hI : q • (1 : Matrix n n ℝ) = φ (diagonal (fun _ => q)) := by
    rw [← map_one φ, ← map_smul, ← diagonal_one, diagonal_smul_eq]
    simp
  rw [hI, hR', ← map_sub, diagonal_sub_eq, ← map_add, diagonal_add]
  refine ⟨conjDiagonal_psd U _ ?_, conjDiagonal_psd U _ ?_⟩
  · intro i
    exact sub_nonneg.mpr ((norm_encloses_eigenvalues hR i).2.trans hq)
  · intro i
    linarith [(norm_encloses_eigenvalues hR i).1]

theorem norm_le_of_psd_interval {R : Matrix n n ℝ} (hR : R.IsHermitian)
    {q : ℝ} (hq : 0 ≤ q)
    (hu : (q • (1 : Matrix n n ℝ) - R).PosSemidef)
    (hl : (q • (1 : Matrix n n ℝ) + R).PosSemidef) : ‖R‖ ≤ q := by
  let U := hR.eigenvectorUnitary
  let φ := conjStarAlgAut ℝ (Matrix n n ℝ) U
  have hR' : R = φ (diagonal hR.eigenvalues) := by simpa [φ,U] using hR.spectral_theorem
  have hundo (A : Matrix n n ℝ) (hh : A.PosSemidef) :
      (φ.symm A).PosSemidef := by
    have heq : φ.symm A = (U : Matrix n n ℝ)ᴴ * A * (U : Matrix n n ℝ) := by
      change (conjStarAlgAut ℝ (Matrix n n ℝ) U).symm A = _
      rw [conjStarAlgAut_symm_apply, Matrix.star_eq_conjTranspose]
    rw [heq]
    exact hh.conjTranspose_mul_mul_same _
  have hI : q • (1 : Matrix n n ℝ) = φ (diagonal (fun _ => q)) := by
    rw [← map_one φ, ← map_smul, ← diagonal_one, diagonal_smul_eq]
    simp
  have hup := hundo _ hu
  have hlo := hundo _ hl
  rw [hI, hR', ← map_sub, StarAlgEquiv.symm_apply_apply, diagonal_sub_eq] at hup
  rw [hI, hR', ← map_add, StarAlgEquiv.symm_apply_apply, diagonal_add] at hlo
  apply norm_le_of_eigenvalue_enclosure hR hq
  intro i
  apply abs_le.mpr
  have h1 := (posSemidef_diagonal_iff.mp hup) i
  have h2 := (posSemidef_diagonal_iff.mp hlo) i
  exact ⟨by linarith, by linarith⟩

/-- Principal compression preserves the Euclidean norm cap. -/
theorem principal_norm_le {R : Matrix n n ℝ} (hR : R.IsHermitian)
    {q : ℝ} (hq : ‖R‖ ≤ q) (e : k ↪ n) : ‖R.submatrix e e‖ ≤ q := by
  obtain ⟨hu,hl⟩ := psd_interval_of_norm hR hq
  have hsub : ((1 : Matrix n n ℝ).submatrix e e) = (1 : Matrix k k ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [e.injective.ne hij, hij]
  apply norm_le_of_psd_interval (hR.submatrix e) ((norm_nonneg _).trans hq)
  · simpa [Matrix.submatrix_sub, Matrix.submatrix_smul, hsub] using hu.submatrix e
  · simpa [Matrix.submatrix_add, Matrix.submatrix_smul, hsub] using hl.submatrix e

/-- A positive system of weighted absolute row bounds controls the norm. -/
theorem norm_le_of_weighted_rows {R : Matrix n n ℝ} (hR : R.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) (d : n → ℝ) (hd : ∀ i, 0 < d i)
    (hrow : ∀ i, ∑ j, |R i j| * d j ≤ s * d i) : ‖R‖ ≤ s := by
  classical
  apply norm_le_of_eigenvalue_enclosure hR hs
  intro a
  let v := hR.eigenvectorBasis a
  have hv : ‖v‖ = 1 := hR.eigenvectorBasis.orthonormal.1 a
  have hne : ∃ j : n, v j ≠ 0 := by
    by_contra! he
    have : v = 0 := by ext i; exact he i
    rw [this, norm_zero] at hv
    norm_num at hv
  obtain ⟨j, hj⟩ := hne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i| / d i)
    ⟨j, Finset.mem_univ _⟩
  let L := |v i| / d i
  have hL : 0 < L := (div_pos (abs_pos.mpr hj) (hd j)).trans_le (hi j (Finset.mem_univ _))
  have hvi : 0 < |v i| := by
    have hprod := (lt_div_iff₀ (hd i)).1 hL
    simpa using hprod
  have hcoord (j : n) : |v j| ≤ L * d j :=
    (div_le_iff₀ (hd j)).1 (hi j (Finset.mem_univ _))
  have heq : ∑ j, R i j * v j = hR.eigenvalues a * v i := by
    simpa [v, Matrix.mulVec, dotProduct] using congrFun (hR.mulVec_eigenvectorBasis a) i
  apply le_of_mul_le_mul_right _ hvi
  calc
    |hR.eigenvalues a| * |v i| = |∑ j, R i j * v j| := by rw [heq, abs_mul]
    _ ≤ ∑ j, |R i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |R i j| * (L * d j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
    _ = L * (∑ j, |R i j| * d j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ L * (s * d i) := mul_le_mul_of_nonneg_left (hrow i) hL.le
    _ = s * |v i| := by dsimp [L]; field_simp [(hd i).ne']

end InverseTrace

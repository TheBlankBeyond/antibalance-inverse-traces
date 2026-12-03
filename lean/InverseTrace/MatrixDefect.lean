import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Principal inverse traces, signature congruence, and block elimination. -/

namespace InverseTrace

open Matrix
open scoped Matrix

variable {ι κ : Type*}

/-- The submatrix on the same specified row and column set. -/
def principal {R : Type*} (M : Matrix ι ι R) (S : Set ι) : Matrix S S R :=
  M.submatrix Subtype.val Subtype.val

/-- Trace of the inverse principal submatrix, with empty trace zero. -/
noncomputable def inverseTrace [Finite ι] (M : Matrix ι ι ℝ) (S : Set ι) : ℝ := by
  classical
  letI := Fintype.ofFinite S
  exact ((principal M S)⁻¹).trace

/-- Four-point sign convention for principal inverse-trace supermodularity. -/
noncomputable def fourPoint [Finite ι] (M : Matrix ι ι ℝ)
    (S : Set ι) (i j : ι) : ℝ :=
  inverseTrace M (insert i (insert j S)) - inverseTrace M (insert i S) -
    inverseTrace M (insert j S) + inverseTrace M S

/-- Adding or changing entries outside the ambient witness block preserves its defect. -/
theorem fourPoint_eq_of_agree [Finite ι] {M N : Matrix ι ι ℝ}
    {U S : Set ι} {i j : ι} (hS : S ⊆ U) (hi : i ∈ U) (hj : j ∈ U)
    (h : ∀ a ∈ U, ∀ b ∈ U, M a b = N a b) :
    fourPoint M S i j = fourPoint N S i j := by
  have invEq (T : Set ι) (hT : T ⊆ U) : inverseTrace M T = inverseTrace N T := by
    have hp : principal M T = principal N T :=
      Matrix.ext fun a b => h a (hT a.property) b (hT b.property)
    simp only [inverseTrace, hp]
  have hiS : insert i S ⊆ U := Set.insert_subset_iff.mpr ⟨hi, hS⟩
  have hjS : insert j S ⊆ U := Set.insert_subset_iff.mpr ⟨hj, hS⟩
  have hijS : insert i (insert j S) ⊆ U := Set.insert_subset_iff.mpr ⟨hi, hjS⟩
  unfold fourPoint
  rw [invEq _ hijS, invEq _ hiS, invEq _ hjS, invEq _ hS]

/-- Signature congruence written entrywise, which commutes with principal restriction. -/
def switch {R : Type*} [Mul R] (d : ι → R) (M : Matrix ι ι R) : Matrix ι ι R :=
  fun i j => d i * M i j * d j

theorem switch_eq_diagonal [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (M : Matrix ι ι ℝ) :
    switch d M = diagonal d * M * diagonal d := by
  ext i j
  simp [switch, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem switch_inverse [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i * d i = 1) (M : Matrix ι ι ℝ) :
    (switch d M)⁻¹ = switch d M⁻¹ := by
  have hD : diagonal d * diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd]
  have hInv : (diagonal d)⁻¹ = diagonal d := Matrix.inv_eq_left_inv hD
  simp only [switch_eq_diagonal, Matrix.mul_inv_rev, hInv, Matrix.mul_assoc]

theorem trace_switch [Fintype ι] (d : ι → ℝ)
    (hd : ∀ i, d i * d i = 1) (M : Matrix ι ι ℝ) :
    (switch d M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, switch]
  apply Finset.sum_congr rfl
  intro i _
  calc
    d i * M i i * d i = M i i * (d i * d i) := by ring
    _ = M i i := by rw [hd, mul_one]

theorem inverseTrace_switch [Finite ι] (d : ι → ℝ)
    (hd : ∀ i, d i * d i = 1) (M : Matrix ι ι ℝ) (S : Set ι) :
    inverseTrace (switch d M) S = inverseTrace M S := by
  classical
  letI := Fintype.ofFinite S
  change ((switch (fun i : S => d i) (principal M S))⁻¹).trace =
    ((principal M S)⁻¹).trace
  rw [switch_inverse (ι := S) _ (fun i : S => hd i)]
  exact trace_switch (ι := S) _ (fun i : S => hd i) _

theorem fourPoint_switch [Finite ι] (d : ι → ℝ)
    (hd : ∀ i, d i * d i = 1) (M : Matrix ι ι ℝ) (S : Set ι) (i j : ι) :
    fourPoint (switch d M) S i j = fourPoint M S i j := by
  simp only [fourPoint, inverseTrace_switch d hd]

theorem posDef_switch_iff [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i * d i = 1) (M : Matrix ι ι ℝ) :
    (switch d M).PosDef ↔ M.PosDef := by
  have hD : diagonal d * diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd]
  have hUnit : IsUnit (diagonal d) := isUnit_iff_exists.mpr ⟨diagonal d, hD, hD⟩
  have hstar : star (diagonal d) = diagonal d := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    simp
  simpa only [hstar, ← switch_eq_diagonal] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := M) hUnit)

/-- A basic identity for block inverse traces. Dimensions are arbitrary, including empty blocks. -/
theorem trace_inv_fromBlocks {R : Type*} [Field R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (D : Matrix κ κ R) (hD : IsUnit D)
    (hH : IsUnit (A - B * D⁻¹ * C)) :
    ((fromBlocks A B C D)⁻¹).trace =
      (D⁻¹).trace + ((A - B * D⁻¹ * C)⁻¹).trace +
        ((A - B * D⁻¹ * C)⁻¹ * (B * D⁻¹ * D⁻¹ * C)).trace := by
  letI : Invertible D := hD.invertible
  have hinv : ⅟D = D⁻¹ := Matrix.invOf_eq_nonsing_inv D
  letI : Invertible (A - B * ⅟D * C) :=
    (show IsUnit (A - B * ⅟D * C) by simpa only [hinv] using hH).invertible
  letI := Matrix.fromBlocks₂₂Invertible A B C D
  have hform := Matrix.invOf_fromBlocks₂₂_eq A B C D
  simp only [Matrix.invOf_eq_nonsing_inv] at hform
  rw [hform]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Finset.sum_add_distrib]
  have cycle :
      (D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹).trace =
        ((A - B * D⁻¹ * C)⁻¹ * (B * D⁻¹ * D⁻¹ * C)).trace := by
    calc
      _ = ((D⁻¹ * C) * ((A - B * D⁻¹ * C)⁻¹ * B * D⁻¹)).trace := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.trace_mul_comm (D⁻¹ * C) _]
        simp only [Matrix.mul_assoc]
  unfold Matrix.trace Matrix.diag at cycle
  rw [cycle]
  abel

/-- A singleton top block, retaining the selected endpoint and the entire base. -/
def keepEndpoint {R : Type*} (i : Fin 2)
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) κ R)
    (C : Matrix κ (Fin 2) R) (D : Matrix κ κ R) :
    Matrix (Fin 1 ⊕ κ) (Fin 1 ⊕ κ) R :=
  fromBlocks (A.submatrix (fun _ => i) (fun _ => i)) (B.submatrix (fun _ => i) id)
    (C.submatrix id (fun _ => i)) D

private theorem inv_fin_one {R : Type*} [Field R] (u : R) (hu : u ≠ 0) :
    (!![u] : Matrix (Fin 1) (Fin 1) R)⁻¹ = !![u⁻¹] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, hu]

private theorem inv_symm_fin_two {R : Type*} [Field R] (u v w : R)
    (hdet : u * v - w ^ 2 ≠ 0) :
    (!![u, w; w, v] : Matrix (Fin 2) (Fin 2) R)⁻¹ =
      !![v / (u*v - w^2), -w / (u*v - w^2);
        -w / (u*v - w^2), u / (u*v - w^2)] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hdet] <;> ring

theorem trace_inv_keepEndpoint {R : Type*} [Field R] [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) κ R)
    (C : Matrix κ (Fin 2) R) (D : Matrix κ κ R) (i : Fin 2)
    (hD : IsUnit D) (hi : (A - B * D⁻¹ * C) i i ≠ 0) :
    ((keepEndpoint i A B C D)⁻¹).trace =
      (D⁻¹).trace + (1 + (B * D⁻¹ * D⁻¹ * C) i i) /
        (A - B * D⁻¹ * C) i i := by
  let H := A - B * D⁻¹ * C
  let K := B * D⁻¹ * D⁻¹ * C
  let e : Fin 1 → Fin 2 := fun _ => i
  have hH : A.submatrix e e - B.submatrix e id * D⁻¹ * C.submatrix id e = !![H i i] := by
    ext p q
    fin_cases p
    fin_cases q
    rfl
  have hK : B.submatrix e id * D⁻¹ * D⁻¹ * C.submatrix id e = !![K i i] := by
    ext p q
    fin_cases p
    fin_cases q
    rfl
  have hu : IsUnit (!![H i i] : Matrix (Fin 1) (Fin 1) R) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one_of]
    exact isUnit_iff_ne_zero.mpr hi
  have h := trace_inv_fromBlocks (A.submatrix e e) (B.submatrix e id)
    (C.submatrix id e) D hD (by rw [hH]; exact hu)
  rw [hH, hK, inv_fin_one _ hi] at h
  change ((keepEndpoint i A B C D)⁻¹).trace =
    (D⁻¹).trace + (1 + K i i) / H i i
  unfold keepEndpoint
  change ((fromBlocks (A.submatrix e e) (B.submatrix e id) (C.submatrix id e) D)⁻¹).trace = _
  rw [h]
  simp [H, Matrix.trace_fin_one, Matrix.mul_apply, div_eq_mul_inv]
  ring

/-- Block-form four-point defect with an arbitrary finite base and two distinguished endpoints.
The hypotheses record nonvanishing of the Schur pivots and symmetry of its effective blocks. -/
theorem fourPoint_block_formula {R : Type*} [Field R] [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) κ R)
    (C : Matrix κ (Fin 2) R) (D : Matrix κ κ R) (hD : IsUnit D)
    (u v w α β γ : R)
    (hH : A - B * D⁻¹ * C = !![u, w; w, v])
    (hK : B * D⁻¹ * D⁻¹ * C = !![α, β; β, γ])
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : u * v - w ^ 2 ≠ 0) :
    ((fromBlocks A B C D)⁻¹).trace -
      ((keepEndpoint 0 A B C D)⁻¹).trace -
      ((keepEndpoint 1 A B C D)⁻¹).trace + (D⁻¹).trace =
      w * (w * (v * (1 + α) + u * (1 + γ)) - 2*u*v*β) /
        (u * v * (u*v - w^2)) := by
  have hh : IsUnit (A - B * D⁻¹ * C) := by
    rw [hH, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    exact isUnit_iff_ne_zero.mpr (by simpa [pow_two] using hd)
  have h := trace_inv_fromBlocks A B C D hD hh
  have h0 := trace_inv_keepEndpoint A B C D 0 hD (by simpa only [hH] using hu)
  have h1 := trace_inv_keepEndpoint A B C D 1 hD (by simpa only [hH] using hv)
  rw [hH, hK, inv_symm_fin_two u v w hd] at h
  rw [hH, hK] at h0 h1
  rw [h, h0, h1]
  simp [Matrix.trace_fin_two]
  have hd' : v*u - w^2 ≠ 0 := by rwa [mul_comm v u]
  field_simp [hu, hv, hd, hd']
  ring

/-- The tuned effective edge guarantees a strictly negative block four-point defect. -/
theorem tuned_defect_negative {α β γ : ℝ} (hβ : 0 < β)
    (hab : 2 * β ≤ α + γ) :
    let w := β / (2 + α + γ)
    0 < w ∧ w < 1 ∧
      w * (w * ((1 + α) + (1 + γ)) - 2*β) / (1-w^2) =
        -(w*β)/(1-w^2) ∧ -(w*β)/(1-w^2) < 0 := by
  dsimp
  have hden : 0 < 2 + α + γ := by linarith
  let w := β / (2 + α + γ)
  have hw0 : 0 < w := div_pos hβ hden
  have hw1 : w < 1 := (div_lt_one hden).mpr (by linarith)
  have hw2 : 0 < 1-w^2 := by nlinarith
  have hprod : w * ((1 + α) + (1 + γ)) = β := by
    rw [show (1 + α) + (1 + γ) = 2 + α + γ by ring]
    exact div_mul_cancel₀ β hden.ne'
  change 0 < w ∧ w < 1 ∧ _ / (1-w^2) = -(w*β)/(1-w^2) ∧ _
  refine ⟨hw0, hw1, ?_, div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hw0 hβ)) hw2⟩
  change w * (w * ((1 + α) + (1 + γ)) - 2*β) / (1-w^2) = _
  rw [hprod]
  ring

/-- The strict positive-definiteness version of the Schur complement test. -/
theorem posDef_fromBlocks_iff [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {D : Matrix κ κ ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  letI : Invertible D := hD.isUnit.invertible
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec,
    Matrix.IsHermitian.fromBlocks₂₂ A B hD.1]
  constructor
  · rintro ⟨hH, h⟩
    refine ⟨hH, fun x hx => ?_⟩
    let y := -((D⁻¹ * Bᴴ) *ᵥ x)
    have nz : (x ⊕ᵥ y) ≠ 0 := by
      intro e
      apply hx
      ext i
      exact congrFun e (Sum.inl i)
    have hh := h nz
    rw [dotProduct_mulVec, schur_complement_eq₂₂ A B _ _ hD.1] at hh
    rw [show (D⁻¹ * Bᴴ) *ᵥ x + y = 0 by exact add_neg_cancel _] at hh
    simpa [← dotProduct_mulVec] using hh
  · rintro ⟨hH, h⟩
    refine ⟨hH, fun v hv => ?_⟩
    let x := v ∘ Sum.inl
    let y := v ∘ Sum.inr
    let z := (D⁻¹ * Bᴴ) *ᵥ x + y
    rw [dotProduct_mulVec, ← Sum.elim_comp_inl_inr v,
      schur_complement_eq₂₂ A B _ _ hD.1]
    change 0 < star z ᵥ* D ⬝ᵥ z + star x ᵥ* (A - B * D⁻¹ * Bᴴ) ⬝ᵥ x
    simp only [← dotProduct_mulVec]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy0
        apply hv
        ext i
        cases i with
        | inl i => exact congrFun hx i
        | inr i => exact congrFun hy0 i
      have hzy : z = y := by simp [z, hx]
      rw [hzy, hx]
      simpa using hD.dotProduct_mulVec_pos hy
    · exact add_pos_of_nonneg_of_pos (hD.posSemidef.dotProduct_mulVec_nonneg _) (h hx)

/-- Entrywise nonnegativity of the inverse of a real SPD Stieltjes matrix. -/
theorem inverse_nonnegative_of_stieltjes [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (i j : ι) : 0 ≤ M⁻¹ i j := by
  classical
  let b : ι → ℝ := Pi.single j 1
  let y : ι → ℝ := M⁻¹ *ᵥ b
  let xp : ι → ℝ := fun k => max (y k) 0
  let xm : ι → ℝ := fun k => max (-y k) 0
  have hy : M *ᵥ y = b := by
    rw [show y = M⁻¹ *ᵥ b by rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit),
      Matrix.one_mulVec]
  have hp0 (k : ι) : 0 ≤ xp k := le_max_right _ _
  have hm0 (k : ι) : 0 ≤ xm k := le_max_right _ _
  have hdecomp : y = xp - xm := by
    ext k
    change y k = max (y k) 0 - max (-y k) 0
    by_cases hk : 0 ≤ y k
    · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), sub_zero]
    · rw [max_eq_right (le_of_not_ge hk), max_eq_left (by linarith)]
      ring
  have hcross : xm ⬝ᵥ (M *ᵥ xp) ≤ 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_nonpos
    intro k _
    apply Finset.sum_nonpos
    intro l _
    by_cases hkl : k = l
    · subst l
      by_cases hk : 0 ≤ y k
      · have hz : xm k = 0 := max_eq_right (neg_nonpos.mpr hk)
        simp [hz]
      · have hz : xp k = 0 := max_eq_right (le_of_not_ge hk)
        simp [hz]
    · exact mul_nonpos_of_nonneg_of_nonpos (hm0 _)
        (mul_nonpos_of_nonpos_of_nonneg (hoff _ _ hkl) (hp0 _))
  have hb : 0 ≤ xm ⬝ᵥ b := by
    simp only [dotProduct]
    apply Finset.sum_nonneg
    intro k _
    refine mul_nonneg (hm0 _) ?_
    by_cases hkj : k = j
    · subst k
      simp [b]
    · simp [b, Pi.single_eq_of_ne hkj]
  have hm : xm = 0 := by
    by_contra hn
    have hpos : 0 < xm ⬝ᵥ (M *ᵥ xm) := by
      simpa using hM.dotProduct_mulVec_pos hn
    rw [← hy, hdecomp, Matrix.mulVec_sub, dotProduct_sub] at hb
    linarith
  have hy0 : 0 ≤ y i := by
    rw [hdecomp, hm, sub_zero]
    exact hp0 _
  simpa [y, b, Matrix.mulVec_single] using hy0

private theorem symm_fin_two_form (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsHermitian) :
    H = !![H 0 0, H 0 1; H 0 1, H 1 1] := by
  have h10 : H 1 0 = H 0 1 := by
    simpa using congrFun (congrFun hH.eq 0) 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10]

private theorem correction_as_gram [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin 2) κ ℝ) {D : Matrix κ κ ℝ} (hD : D.IsHermitian) :
    B * D⁻¹ * D⁻¹ * Bᴴ = (B * D⁻¹) * (B * D⁻¹)ᴴ := by
  rw [Matrix.conjTranspose_mul, hD.inv.eq]
  simp only [Matrix.mul_assoc]

/-- The Schur-complement proof of Stieltjes four-point nonnegativity in endpoint/base
coordinates. The base can have any finite cardinality. -/
theorem stieltjes_block_defect_nonneg [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) κ ℝ)
    (D : Matrix κ κ ℝ) (hD : D.PosDef) (hM : (fromBlocks A B Bᴴ D).PosDef)
    (hA : A 0 1 ≤ 0) (hB : ∀ i j, B i j ≤ 0)
    (hOff : ∀ i j, i ≠ j → D i j ≤ 0) :
    0 ≤ ((fromBlocks A B Bᴴ D)⁻¹).trace -
      ((keepEndpoint 0 A B Bᴴ D)⁻¹).trace -
      ((keepEndpoint 1 A B Bᴴ D)⁻¹).trace + (D⁻¹).trace := by
  let P := B * D⁻¹
  let H := A - B * D⁻¹ * Bᴴ
  let K := B * D⁻¹ * D⁻¹ * Bᴴ
  have hH : H.PosDef := (posDef_fromBlocks_iff A B hD).mp hM
  have hP (i : Fin 2) (j : κ) : P i j ≤ 0 := by
    change (B * D⁻¹) i j ≤ 0
    rw [Matrix.mul_apply]
    exact Finset.sum_nonpos fun l _ => mul_nonpos_of_nonpos_of_nonneg (hB i l)
      (inverse_nonnegative_of_stieltjes hD hOff l j)
  have hKform : K = P * Pᴴ := correction_as_gram B hD.1
  have hK : K.IsHermitian := by
    rw [hKform]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  have hK0 (i j : Fin 2) : 0 ≤ K i j := by
    rw [hKform, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg_of_nonpos_of_nonpos (hP i l)
      (by simpa using hP j l)
  have hw : H 0 1 ≤ 0 := by
    change A 0 1 - (P * Bᴴ) 0 1 ≤ 0
    have hb0 : 0 ≤ (P * Bᴴ) 0 1 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg_of_nonpos_of_nonpos (hP 0 l)
        (by simpa using hB 1 l)
    linarith
  have hu : 0 < H 0 0 := hH.diag_pos
  have hv : 0 < H 1 1 := hH.diag_pos
  have hd : 0 < H 0 0 * H 1 1 - H 0 1 ^ 2 := by
    have det := hH.det_pos
    rw [symm_fin_two_form H hH.1, Matrix.det_fin_two_of] at det
    simpa [pow_two] using det
  rw [fourPoint_block_formula A B Bᴴ D hD.isUnit
    (H 0 0) (H 1 1) (H 0 1) (K 0 0) (K 0 1) (K 1 1)
    (symm_fin_two_form H hH.1) (symm_fin_two_form K hK) hu.ne' hv.ne' hd.ne']
  apply div_nonneg _ (by positivity)
  apply mul_nonneg_of_nonpos_of_nonpos hw
  have h1 : 0 ≤ H 1 1 * (1 + K 0 0) + H 0 0 * (1 + K 1 1) := by
    have := hK0 0 0
    have := hK0 1 1
    positivity
  have h2 := mul_nonpos_of_nonpos_of_nonneg hw h1
  have h3 : 0 ≤ 2 * H 0 0 * H 1 1 * K 0 1 := by
    have := hK0 0 1
    positivity
  linarith

/-- Trace of the nonsingular inverse is unchanged by simultaneous reindexing. -/
theorem trace_inv_submatrix_equiv {R : Type*} [Field R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι ι R) (e : κ ≃ ι) :
    ((M.submatrix e e)⁻¹).trace = (M⁻¹).trace := by
  rw [Matrix.inv_submatrix_equiv]
  exact e.sum_comp fun i => M⁻¹ i i

/-- The Gram entries for the two endpoint coupling rows satisfy the needed Cauchy bound. -/
theorem correction_offdiag_le [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin 2) κ ℝ) {D : Matrix κ κ ℝ} (hD : D.IsHermitian) :
    let K := B * D⁻¹ * D⁻¹ * Bᴴ
    2 * K 0 1 ≤ K 0 0 + K 1 1 := by
  dsimp only
  rw [correction_as_gram B hD]
  let P := B * D⁻¹
  change 2 * (P * Pᴴ) 0 1 ≤ (P * Pᴴ) 0 0 + (P * Pᴴ) 1 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (P 0 k - P 1 k)]

private theorem unit_diag_symm_fin_two_posDef (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    ( !![1, w; w, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hxs : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hn
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hx
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hl := mul_pos (sub_pos.mpr hw1) hxs
    have hh := mul_nonneg hw0 (sq_nonneg (x 0 + x 1))
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith only [hl, hh]

/-- Tune the symmetric endpoint coupling while holding the finite SPD base fixed.

The positivity hypothesis is on the off-diagonal Gram entry of the coupling rows. In
the cycle construction it arises from the two endpoint-to-endpoint inverse path entries. -/
theorem tuned_block_witness [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin 2) κ ℝ) (D : Matrix κ κ ℝ) (hD : D.PosDef)
    (hb : 0 < (B * D⁻¹ * D⁻¹ * Bᴴ) 0 1) :
    let K := B * D⁻¹ * D⁻¹ * Bᴴ
    let β := K 0 1
    let w := β / (2 + K 0 0 + K 1 1)
    let A := ( !![1, w; w, 1] : Matrix (Fin 2) (Fin 2) ℝ) + B * D⁻¹ * Bᴴ
    (fromBlocks A B Bᴴ D).PosDef ∧
      ((fromBlocks A B Bᴴ D)⁻¹).trace -
        ((keepEndpoint 0 A B Bᴴ D)⁻¹).trace -
        ((keepEndpoint 1 A B Bᴴ D)⁻¹).trace + (D⁻¹).trace =
        -(w * β) / (1 - w ^ 2) ∧
      -(w * β) / (1 - w ^ 2) < 0 := by
  let K := B * D⁻¹ * D⁻¹ * Bᴴ
  let β := K 0 1
  let w := β / (2 + K 0 0 + K 1 1)
  let A := ( !![1, w; w, 1] : Matrix (Fin 2) (Fin 2) ℝ) + B * D⁻¹ * Bᴴ
  change (fromBlocks A B Bᴴ D).PosDef ∧ _ = -(w * β) / (1-w^2) ∧ _
  have hK : K.IsHermitian := by
    change (B * D⁻¹ * D⁻¹ * Bᴴ).IsHermitian
    rw [correction_as_gram B hD.1]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  have hH : A - B * D⁻¹ * Bᴴ = !![1, w; w, 1] := by
    dsimp only [A]
    exact add_sub_cancel_right _ _
  have hw : 0 < w ∧ w < 1 ∧
      w * (w * ((1 + K 0 0) + (1 + K 1 1)) - 2*β) / (1-w^2) =
        -(w*β)/(1-w^2) ∧ -(w*β)/(1-w^2) < 0 :=
    tuned_defect_negative hb (correction_offdiag_le B hD.1)
  have hp := unit_diag_symm_fin_two_posDef w hw.1.le hw.2.1
  have hD2 : 1 * 1 - w^2 ≠ 0 := by nlinarith [hw.1, hw.2.1]
  refine ⟨(posDef_fromBlocks_iff A B hD).mpr (hH ▸ hp), ?_, hw.2.2.2⟩
  rw [fourPoint_block_formula A B Bᴴ D hD.isUnit
    1 1 w (K 0 0) β (K 1 1) hH (symm_fin_two_form K hK)
    one_ne_zero one_ne_zero hD2]
  simpa only [one_mul, mul_one] using hw.2.2.1

/-- Coordinate map for an ordered pair of endpoints. -/
def endpointIndex (i j : ι) : Fin 2 → ι := ![i, j]

private noncomputable def twoEndpointEquiv (S : Set ι) (i j : ι)
    (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    (Fin 2 ⊕ S) ≃ (insert i (insert j S) : Set ι) := by
  let f : (Fin 2 ⊕ S) → ι := Sum.elim (endpointIndex i j) Subtype.val
  have hf (x : Fin 2 ⊕ S) : f x ∈ insert i (insert j S) := by
    cases x with
    | inl a => fin_cases a <;> simp [f, endpointIndex]
    | inr s => exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ s.property)
  refine Equiv.ofBijective (fun x => ⟨f x, hf x⟩) ⟨?_, ?_⟩
  · intro a b hab
    have h : f a = f b := congrArg Subtype.val hab
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a <;> fin_cases b <;> simp_all [f, endpointIndex]
    · fin_cases a
      · have he : i = (b : ι) := by simpa [f, endpointIndex] using h
        exact False.elim (hi (he.symm ▸ b.property))
      · have he : j = (b : ι) := by simpa [f, endpointIndex] using h
        exact False.elim (hj (he.symm ▸ b.property))
    · fin_cases b
      · have he : (a : ι) = i := by simpa [f, endpointIndex] using h
        exact False.elim (hi (he ▸ a.property))
      · have he : (a : ι) = j := by simpa [f, endpointIndex] using h
        exact False.elim (hj (he ▸ a.property))
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro v
    rcases Set.mem_insert_iff.mp v.property with hv | hv
    · exact ⟨Sum.inl 0, Subtype.ext (by simpa [f, endpointIndex] using hv.symm)⟩
    · rcases Set.mem_insert_iff.mp hv with hv | hv
      · exact ⟨Sum.inl 1, Subtype.ext (by simpa [f, endpointIndex] using hv.symm)⟩
      · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩

private noncomputable def oneEndpointEquiv (S : Set ι) (i : ι) (hi : i ∉ S) :
    (Fin 1 ⊕ S) ≃ (insert i S : Set ι) := by
  let f : (Fin 1 ⊕ S) → ι := Sum.elim (fun _ => i) Subtype.val
  have hf (x : Fin 1 ⊕ S) : f x ∈ insert i S := by
    cases x with
    | inl a => simp [f]
    | inr s => exact Set.mem_insert_of_mem _ s.property
  refine Equiv.ofBijective (fun x => ⟨f x, hf x⟩) ⟨?_, ?_⟩
  · intro a b hab
    have h : f a = f b := congrArg Subtype.val hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · have he : i = (b : ι) := h
      exact False.elim (hi (he.symm ▸ b.property))
    · have he : (a : ι) = i := h
      exact False.elim (hi (he ▸ a.property))
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro v
    rcases Set.mem_insert_iff.mp v.property with hv | hv
    · exact ⟨Sum.inl 0, Subtype.ext (by simpa [f] using hv.symm)⟩
    · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩

/-- Reindex a principal inverse trace along an arbitrary equivalence. -/
theorem inverseTrace_eq_reindex [Finite ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) {S : Set ι} (e : κ ≃ S) :
    inverseTrace M S =
      ((M.submatrix (fun x => (e x).val) (fun x => (e x).val))⁻¹).trace := by
  classical
  letI := Fintype.ofFinite S
  exact (trace_inv_submatrix_equiv (principal M S) e).symm

private theorem fromBlocks_eq_pair_reindex (M : Matrix ι ι ℝ) (S : Set ι)
    (i j : ι) (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    let A := M.submatrix (endpointIndex i j) (endpointIndex i j)
    let B := M.submatrix (endpointIndex i j) (Subtype.val : S → ι)
    let C := M.submatrix (Subtype.val : S → ι) (endpointIndex i j)
    let D := principal M S
    let e := twoEndpointEquiv S i j hij hi hj
    fromBlocks A B C D = M.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) := by
  dsimp only
  ext p q
  rcases p with p | p <;> rcases q with q | q <;> rfl

private theorem keepEndpoint_eq_single_reindex (M : Matrix ι ι ℝ) (S : Set ι)
    (i j : ι) (k : Fin 2) (hk : endpointIndex i j k ∉ S) :
    let A := M.submatrix (endpointIndex i j) (endpointIndex i j)
    let B := M.submatrix (endpointIndex i j) (Subtype.val : S → ι)
    let C := M.submatrix (Subtype.val : S → ι) (endpointIndex i j)
    let D := principal M S
    let e := oneEndpointEquiv S (endpointIndex i j k) hk
    keepEndpoint k A B C D = M.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) := by
  dsimp only
  ext p q
  rcases p with p | p <;> rcases q with q | q <;> rfl

/-- The principal inverse-trace defect is the block four-point defect after reindexing. -/
theorem fourPoint_eq_blocks [Finite ι] (M : Matrix ι ι ℝ)
    (S : Set ι) (i j : ι) (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    [Fintype S] [DecidableEq S] :
    let A := M.submatrix (endpointIndex i j) (endpointIndex i j)
    let B := M.submatrix (endpointIndex i j) (Subtype.val : S → ι)
    let C := M.submatrix (Subtype.val : S → ι) (endpointIndex i j)
    let D := principal M S
    fourPoint M S i j =
      ((fromBlocks A B C D)⁻¹).trace -
        ((keepEndpoint 0 A B C D)⁻¹).trace -
        ((keepEndpoint 1 A B C D)⁻¹).trace + (D⁻¹).trace := by
  let A := M.submatrix (endpointIndex i j) (endpointIndex i j)
  let B := M.submatrix (endpointIndex i j) (Subtype.val : S → ι)
  let C := M.submatrix (Subtype.val : S → ι) (endpointIndex i j)
  let D := principal M S
  change fourPoint M S i j =
      ((fromBlocks A B C D)⁻¹).trace -
        ((keepEndpoint 0 A B C D)⁻¹).trace -
        ((keepEndpoint 1 A B C D)⁻¹).trace + (D⁻¹).trace
  unfold fourPoint
  rw [inverseTrace_eq_reindex M (twoEndpointEquiv S i j hij hi hj),
    inverseTrace_eq_reindex M (oneEndpointEquiv S i hi),
    inverseTrace_eq_reindex M (oneEndpointEquiv S j hj),
    inverseTrace_eq_reindex M (Equiv.refl S)]
  rw [show fromBlocks A B C D =
        M.submatrix (Subtype.val ∘ twoEndpointEquiv S i j hij hi hj)
          (Subtype.val ∘ twoEndpointEquiv S i j hij hi hj) from
        fromBlocks_eq_pair_reindex M S i j hij hi hj,
      show keepEndpoint 0 A B C D = M.submatrix (Subtype.val ∘ oneEndpointEquiv S i hi)
        (Subtype.val ∘ oneEndpointEquiv S i hi) from keepEndpoint_eq_single_reindex M S i j 0 hi,
      show keepEndpoint 1 A B C D = M.submatrix (Subtype.val ∘ oneEndpointEquiv S j hj)
        (Subtype.val ∘ oneEndpointEquiv S j hj) from keepEndpoint_eq_single_reindex M S i j 1 hj]; rfl

/-- The block trace difference is the actual four-point defect on the two
endpoint coordinates outside the base indexed by `κ`. -/
theorem fourPoint_fromBlocks [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) κ ℝ)
    (C : Matrix κ (Fin 2) ℝ) (D : Matrix κ κ ℝ) :
    fourPoint (fromBlocks A B C D) (Set.range (Sum.inr : κ → Fin 2 ⊕ κ))
        (Sum.inl 0) (Sum.inl 1) =
      ((fromBlocks A B C D)⁻¹).trace - ((keepEndpoint 0 A B C D)⁻¹).trace -
        ((keepEndpoint 1 A B C D)⁻¹).trace + (D⁻¹).trace := by
  let M := fromBlocks A B C D
  let S : Set (Fin 2 ⊕ κ) := Set.range Sum.inr
  let i : Fin 2 ⊕ κ := Sum.inl 0
  let j : Fin 2 ⊕ κ := Sum.inl 1
  have hi : i ∉ S := by simp [i, S]
  have hj : j ∉ S := by simp [j, S]
  have hij : i ≠ j := by simp [i, j]
  let e := Equiv.ofInjective (Sum.inr : κ → Fin 2 ⊕ κ) Sum.inr_injective
  let f := (Equiv.sumCongr (Equiv.refl (Fin 2)) e).trans (twoEndpointEquiv S i j hij hi hj)
  let f0 := (Equiv.sumCongr (Equiv.refl (Fin 1)) e).trans (oneEndpointEquiv S i hi)
  let f1 := (Equiv.sumCongr (Equiv.refl (Fin 1)) e).trans (oneEndpointEquiv S j hj)
  change fourPoint M S i j = _
  unfold fourPoint
  rw [inverseTrace_eq_reindex M f, inverseTrace_eq_reindex M f0,
    inverseTrace_eq_reindex M f1, inverseTrace_eq_reindex M e]
  have hf (x : Fin 2 ⊕ κ) : (f x).val = x := by
    rcases x with a | s
    · fin_cases a <;> rfl
    · rfl
  have hf0 (x : Fin 1 ⊕ κ) : (f0 x).val = Sum.elim (fun _ => i) Sum.inr x := by
    rcases x with a | s <;> rfl
  have hf1 (x : Fin 1 ⊕ κ) : (f1 x).val = Sum.elim (fun _ => j) Sum.inr x := by
    rcases x with a | s <;> rfl
  simp only [hf, hf0, hf1]
  have hM : M.submatrix id id = M := rfl
  have h0 : M.submatrix (Sum.elim (fun _ : Fin 1 => i) Sum.inr)
      (Sum.elim (fun _ : Fin 1 => i) Sum.inr) = keepEndpoint 0 A B C D := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> rfl
  have h1 : M.submatrix (Sum.elim (fun _ : Fin 1 => j) Sum.inr)
      (Sum.elim (fun _ : Fin 1 => j) Sum.inr) = keepEndpoint 1 A B C D := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> rfl
  change (M.submatrix id id)⁻¹.trace - _ - _ + (M.submatrix Sum.inr Sum.inr)⁻¹.trace = _
  rw [hM, h0, h1]
  rfl

/-- Stieltjes matrices have nonnegative principal inverse-trace defects. -/
theorem fourPoint_stieltjes_nonneg [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : M.PosDef) (hOff : ∀ i j, i ≠ j → M i j ≤ 0)
    (S : Set ι) (i j : ι) (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    0 ≤ fourPoint M S i j := by
  classical
  letI := Fintype.ofFinite S
  let A := M.submatrix (endpointIndex i j) (endpointIndex i j)
  let B := M.submatrix (endpointIndex i j) (Subtype.val : S → ι)
  let C := M.submatrix (Subtype.val : S → ι) (endpointIndex i j)
  let D := principal M S
  let e := twoEndpointEquiv S i j hij hi hj
  have hC : C = Bᴴ := by
    ext a b
    have hc := congrFun (congrFun hM.1.eq a.val) (endpointIndex i j b)
    simpa [B, C] using hc.symm
  have hF : (fromBlocks A B C D).PosDef := by
    rw [show fromBlocks A B C D = M.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)
      from fromBlocks_eq_pair_reindex M S i j hij hi hj]
    exact hM.submatrix (Subtype.val_injective.comp e.injective)
  have hD : D.PosDef := hM.submatrix Subtype.val_injective
  rw [fourPoint_eq_blocks M S i j hij hi hj]
  change 0 ≤ ((fromBlocks A B C D)⁻¹).trace -
    ((keepEndpoint 0 A B C D)⁻¹).trace - ((keepEndpoint 1 A B C D)⁻¹).trace + (D⁻¹).trace
  rw [hC] at hF ⊢
  apply stieltjes_block_defect_nonneg A B D hD hF
  · exact hOff i j hij
  · intro p s
    fin_cases p
    · exact hOff i s (fun h => hi (h.symm ▸ s.property))
    · exact hOff j s (fun h => hj (h.symm ▸ s.property))
  · exact fun a b h => hOff _ _ (fun he => h (Subtype.ext he))

/-- Strict positivity propagates through a negative edge in an inverse column of a
Stieltjes matrix. -/
theorem inverse_pos_of_negative_edge [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (hOff : ∀ i j, i ≠ j → D i j ≤ 0)
    {i j k : ι} (hedge : D i k < 0) (hpos : 0 < D⁻¹ k j) :
    0 < D⁻¹ i j := by
  by_contra hn
  have hzero : D⁻¹ i j = 0 :=
    le_antisymm (le_of_not_gt hn) (inverse_nonnegative_of_stieltjes hD hOff i j)
  have hsum : (∑ l : ι, D i l * D⁻¹ l j) < 0 := by
    have hs : (∑ l : ι, D i l * D⁻¹ l j) < ∑ _l : ι, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro l _
        by_cases hl : i = l
        · subst l
          simp [hzero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hOff i l hl)
            (inverse_nonnegative_of_stieltjes hD hOff l j)
      · exact ⟨k, Finset.mem_univ k, mul_neg_of_neg_of_pos hedge hpos⟩
    simpa using hs
  have hunit := Matrix.mul_nonsing_inv D (Matrix.isUnit_iff_isUnit_det D |>.mp hD.isUnit)
  have hv : (∑ l : ι, D i l * D⁻¹ l j) = (1 : Matrix ι ι ℝ) i j := by
    exact congrFun (congrFun hunit i) j
  rw [hv] at hsum
  have hI : 0 ≤ (1 : Matrix ι ι ℝ) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  exact (not_lt_of_ge hI) hsum

/-- Endpoints connected by a finite chain of negative edges have a strictly positive
inverse entry. The chain can consist of a single vertex. -/
theorem inverse_pos_of_negative_chain [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (hOff : ∀ i j, i ≠ j → D i j ≤ 0)
    {m : ℕ} (vertices : Fin (m + 1) → ι)
    (hedge : ∀ i : Fin m, D (vertices i.succ) (vertices i.castSucc) < 0) :
    0 < D⁻¹ (vertices 0) (vertices (Fin.last m)) := by
  have hw (i : Fin (m + 1)) : 0 < D⁻¹ (vertices i) (vertices 0) := by
    induction i using Fin.induction with
    | zero => exact hD.inv.diag_pos
    | succ i ih => exact inverse_pos_of_negative_edge hD hOff (hedge i) ih
  have hsym := congrFun (congrFun hD.inv.1.eq (vertices 0)) (vertices (Fin.last m))
  have he : D⁻¹ (vertices (Fin.last m)) (vertices 0) =
      D⁻¹ (vertices 0) (vertices (Fin.last m)) := by
    simpa using hsym
  rw [← he]
  exact hw _

/-- A signature that makes the off-diagonals nonpositive gives nonnegative
four-point defects for the original positive definite matrix. -/
theorem fourPoint_switch_stieltjes_nonneg [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.PosDef) (d : ι → ℝ) (hd : ∀ i, d i * d i = 1)
    (hOff : ∀ i j, i ≠ j → switch d M i j ≤ 0)
    (S : Set ι) (i j : ι) (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    0 ≤ fourPoint M S i j := by
  rw [← fourPoint_switch d hd M]
  exact fourPoint_stieltjes_nonneg (switch d M) ((posDef_switch_iff d hd M).2 hM)
    hOff S i j hij hi hj

/-- Two retained endpoints attached at the ends of an interior negative path. -/
def pathCoupling {R : Type*} [Neg R] [Zero R] [DecidableEq κ]
    (a b : κ) (ε : R) : Matrix (Fin 2) κ R :=
  fun i j => if (if i = 0 then a else b) = j then -ε else 0

theorem pathCoupling_mul [Fintype κ] [DecidableEq κ] (a b : κ) (ε : ℝ)
    (T : Matrix κ κ ℝ) (i : Fin 2) (j : κ) :
    (pathCoupling a b ε * T) i j = -ε * T (if i = 0 then a else b) j := by
  simp [Matrix.mul_apply, pathCoupling, Finset.sum_ite_eq]

/-- A negative interior path makes the off-diagonal correction of the endpoint
Gram matrix strictly positive. This includes a path with one interior vertex. -/
theorem path_correction_pos [Fintype κ] [DecidableEq κ] {D : Matrix κ κ ℝ}
    (hD : D.PosDef) (hOff : ∀ i j, i ≠ j → D i j ≤ 0) {m : ℕ}
    (vertices : Fin (m + 1) → κ)
    (hedge : ∀ i : Fin m, D (vertices i.succ) (vertices i.castSucc) < 0)
    {ε : ℝ} (hε : 0 < ε) :
    let B := pathCoupling (vertices 0) (vertices (Fin.last m)) ε
    0 < (B * D⁻¹ * D⁻¹ * Bᴴ) 0 1 := by
  let a := vertices 0
  let b := vertices (Fin.last m)
  let B := pathCoupling a b ε
  change 0 < (B * D⁻¹ * D⁻¹ * Bᴴ) 0 1
  rw [correction_as_gram B hD.1]
  have hB0 (k : κ) : (B * D⁻¹) 0 k = -ε * D⁻¹ a k := by
    simpa [B] using pathCoupling_mul a b ε D⁻¹ 0 k
  have hB1 (k : κ) : (B * D⁻¹) 1 k = -ε * D⁻¹ b k := by
    simpa [B] using pathCoupling_mul a b ε D⁻¹ 1 k
  -- Keep the two factor matrices opaque while applying positivity term by term.
  change 0 < ∑ k : κ, (B * D⁻¹) 0 k * (B * D⁻¹) 1 k
  refine Finset.sum_pos' (fun k _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
  · rw [hB0, hB1]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
        (inverse_nonnegative_of_stieltjes hD hOff a k))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
        (inverse_nonnegative_of_stieltjes hD hOff b k))
  · rw [hB0, hB1]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hε)
        (inverse_pos_of_negative_chain hD hOff vertices hedge))
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hε) hD.inv.diag_pos)

end InverseTrace

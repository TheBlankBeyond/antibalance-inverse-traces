import InverseTrace.Bundle
import InverseTrace.MatrixDefect

namespace InverseTrace

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Decrease in the complete inverse trace after removing the selected indices. -/
noncomputable def residualGain (P : Matrix n n ℝ) (A : Set n) : ℝ :=
  trace P⁻¹ - inverseTrace P Aᶜ

omit [DecidableEq n] in
theorem covariance_row_gram (C : Matrix n n ℝ) (hC : C.IsHermitian)
    {k : Type*} (e : k → n) :
    let Z := C.submatrix e (id : n → n)
    Z * Zᴴ = (C * C).submatrix e e := by
  have hsym (i j : n) : star (C i j) = C j i := congrFun (congrFun hC.eq j) i
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.submatrix_apply,
    id_eq, hsym]

/-- The joint gain is a single trace pairing on the selected covariance block. -/
theorem residualGain_trace {P : Matrix n n ℝ} (hP : P.PosDef) (A : Set n)
    [Fintype A] [DecidableEq A] :
    let H := principal P⁻¹ A
    let B := principal (P⁻¹ * P⁻¹) A
    residualGain P A = trace (H⁻¹ * B) := by
  classical
  letI : Fintype (Aᶜ : Set n) := Fintype.ofFinite _
  let e := Equiv.Set.sumCompl A
  let C := P⁻¹.submatrix e e
  have hC := hP.inv.submatrix e.injective
  have htrace := covariance_bundle_identity hC
  change trace C - trace (C⁻¹.toBlocks₂₂)⁻¹ =
    trace (C.toBlocks₁₁⁻¹ * (C.submatrix Sum.inl id * (C.submatrix Sum.inl id)ᴴ)) at htrace
  rw [covariance_row_gram C hC.isHermitian] at htrace
  have htr : trace C = trace P⁻¹ := e.sum_comp (fun i => P⁻¹ i i)
  have hprec : C⁻¹.toBlocks₂₂ = principal P Aᶜ := by
    change ((P⁻¹.submatrix e e)⁻¹).toBlocks₂₂ = _
    rw [Matrix.inv_submatrix_equiv,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)]
    rfl
  have hGram : (C * C).submatrix Sum.inl Sum.inl = principal (P⁻¹ * P⁻¹) A := by
    change (P⁻¹.submatrix e e * P⁻¹.submatrix e e).submatrix Sum.inl Sum.inl = _
    rw [Matrix.submatrix_mul_equiv P⁻¹ P⁻¹ e e e]
    rfl
  rw [htr, hprec, hGram] at htrace
  unfold residualGain
  rw [inverseTrace_eq_reindex P (Equiv.refl (Aᶜ : Set n))]
  exact htrace

/-- All nonempty actual residual bundles have a positive denominator. -/
theorem residualGain_positive {P : Matrix n n ℝ} (hP : P.PosDef) (A : Set n)
    [Fintype A] [DecidableEq A] [Nonempty A] : 0 < residualGain P A := by
  classical
  letI : Fintype (Aᶜ : Set n) := Fintype.ofFinite _
  let e := Equiv.Set.sumCompl A
  let C := P⁻¹.submatrix e e
  have hC := hP.inv.submatrix e.injective
  have hpos := covariance_bundle_positive hC
  have htr : trace C = trace P⁻¹ := e.sum_comp (fun i => P⁻¹ i i)
  have hprec : C⁻¹.toBlocks₂₂ = principal P Aᶜ := by
    change ((P⁻¹.submatrix e e)⁻¹).toBlocks₂₂ = _
    rw [Matrix.inv_submatrix_equiv,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)]
    rfl
  change 0 < trace C - trace (C⁻¹.toBlocks₂₂)⁻¹ at hpos
  unfold residualGain
  rw [inverseTrace_eq_reindex P (Equiv.refl (Aᶜ : Set n))]
  rwa [htr, hprec] at hpos

private theorem trace_diagonal_pair {k : Type*} [Fintype k] [DecidableEq k]
    (d : k → ℝ) (hd : ∀ i, d i ≠ 0) (B : Matrix k k ℝ) :
    trace ((diagonal d)⁻¹ * B) = ∑ i : k, (d i)⁻¹ * B i i := by
  have hi : (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i)
  simp [hi, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]

/-- The same trace pairing becomes the scalar variance quotient for one selection. -/
theorem residualGain_singleton {P : Matrix n n ℝ} (hP : P.PosDef) (i : n) :
    residualGain P ({i} : Set n) = (P⁻¹ i i)⁻¹ * (P⁻¹ * P⁻¹) i i := by
  classical
  let A : Set n := {i}
  letI : Fintype A := Fintype.ofFinite A
  let u : A := ⟨i, by simp [A]⟩
  letI : Unique A := ⟨⟨u⟩, fun y => Subtype.ext (Set.mem_singleton_iff.mp y.property)⟩
  have hH : principal P⁻¹ A = diagonal (fun _ : A => P⁻¹ i i) := by
    ext a b
    rw [Unique.eq_default a, Unique.eq_default b]
    change principal P⁻¹ A u u = diagonal (fun _ : A => P⁻¹ i i) u u
    simp only [diagonal_apply_eq]
    rfl
  have heq := residualGain_trace hP A
  change residualGain P A = trace ((principal P⁻¹ A)⁻¹ * principal (P⁻¹ * P⁻¹) A) at heq
  rw [hH, trace_diagonal_pair _ (fun _ => (hP.inv.diag_pos (i := i)).ne')] at heq
  simpa [u, principal] using heq

/-- Uniform lower bound on the actual principal inverse-trace gains for every
bundle at every residual restriction. Empty bundles are included. -/
theorem principal_inverse_trace_bundle_bound {P : Matrix n n ℝ} (hP : P.PosDef)
    {q : ℝ} (hq : ‖interaction P‖ ≤ q) (hqlt : q < 1)
    {k : Type*} [Fintype k] [DecidableEq k] (e : k ↪ n) (A : Set k)
    [Fintype A] [DecidableEq A] :
    let Q := P.submatrix e e
    (1 - q) * residualGain Q A ≤ ∑ i : A, residualGain Q ({i.val} : Set k) := by
  let Q := P.submatrix e e
  let a : A ↪ k := ⟨Subtype.val, Subtype.val_injective⟩
  have hQ : Q.PosDef := hP.submatrix e.injective
  have hd (i : A) : diag (principal Q⁻¹ A) i ≠ 0 := (hQ.inv.diag_pos (i := i.val)).ne'
  have hb := residual_bundle_trace_bound hP hq hqlt e a
  change (1 - q) * trace ((principal Q⁻¹ A)⁻¹ * (Q⁻¹.submatrix a id * (Q⁻¹.submatrix a id)ᴴ)) ≤
    trace ((diagonal (diag (principal Q⁻¹ A)))⁻¹ * (Q⁻¹.submatrix a id * (Q⁻¹.submatrix a id)ᴴ)) at hb
  rw [covariance_row_gram _ hQ.inv.isHermitian, trace_diagonal_pair _ hd] at hb
  change (1 - q) * residualGain Q A ≤ ∑ i : A, residualGain Q ({i.val} : Set k)
  rw [residualGain_trace hQ A]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro i _
  exact residualGain_singleton hQ i.val

/-- The complete trace ratio is strictly above `1-q` on every nonempty
finite bundle when the norm cap is positive. -/
theorem principal_inverse_trace_bundle_bound_strict {P : Matrix n n ℝ} (hP : P.PosDef)
    {q : ℝ} (hq : ‖interaction P‖ ≤ q) (hqpos : 0 < q) (hqlt : q < 1)
    {k : Type*} [Fintype k] [DecidableEq k] (e : k ↪ n) (A : Set k)
    [Fintype A] [DecidableEq A] [Nonempty A] :
    let Q := P.submatrix e e
    (1 - q) * residualGain Q A < ∑ i : A, residualGain Q ({i.val} : Set k) := by
  let Q := P.submatrix e e
  let a : A ↪ k := ⟨Subtype.val, Subtype.val_injective⟩
  have hQ : Q.PosDef := hP.submatrix e.injective
  have hd (i : A) : diag (principal Q⁻¹ A) i ≠ 0 := (hQ.inv.diag_pos (i := i.val)).ne'
  have hb := residual_bundle_trace_bound_strict hP hq hqpos hqlt e a
  change (1 - q) * trace ((principal Q⁻¹ A)⁻¹ * (Q⁻¹.submatrix a id * (Q⁻¹.submatrix a id)ᴴ)) <
    trace ((diagonal (diag (principal Q⁻¹ A)))⁻¹ * (Q⁻¹.submatrix a id * (Q⁻¹.submatrix a id)ᴴ)) at hb
  rw [covariance_row_gram _ hQ.inv.isHermitian, trace_diagonal_pair _ hd] at hb
  change (1 - q) * residualGain Q A < ∑ i : A, residualGain Q ({i.val} : Set k)
  rw [residualGain_trace hQ A]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro i _
  exact residualGain_singleton hQ i.val

theorem singleton_bundle_ratio_one {P : Matrix n n ℝ} (hP : P.PosDef) (i : n)
    [Fintype ({i} : Set n)] :
    (∑ j : ({i} : Set n), residualGain P {j.val}) / residualGain P {i} = 1 := by
  classical
  let u : ({i} : Set n) := ⟨i, Set.mem_singleton i⟩
  letI : Unique ({i} : Set n) := ⟨⟨u⟩, fun j => Subtype.ext (Set.mem_singleton_iff.mp j.property)⟩
  have hd := (residualGain_positive hP ({i} : Set n)).ne'
  rw [Fintype.sum_unique]
  change residualGain P {i} / residualGain P {i} = 1
  exact div_self hd

end InverseTrace

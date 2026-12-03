import InverseTrace.SharpPrecision
import InverseTrace.SharpScalar
import InverseTrace.Gains
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace InverseTrace

open Matrix
open scoped Matrix.Norms.L2Operator

/-- A symmetric two-by-two matrix with specified symmetric and antisymmetric modes. -/
noncomputable def hubModes (p m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun i j => if i = j then (p + m) / 2 else (p - m) / 2

private theorem hubModes_one : hubModes 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hubModes, Matrix.one_apply]

private theorem hubModes_mul (p m r s : ℝ) :
    hubModes p m * hubModes r s = hubModes (p * r) (m * s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hubModes, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem hubModes_add (p m r s : ℝ) :
    hubModes p m + hubModes r s = hubModes (p + r) (m + s) := by
  ext i j
  by_cases hij : i = j <;> simp [hubModes, hij] <;> ring

private theorem hubModes_inv {p m : ℝ} (hp : p ≠ 0) (hm : m ≠ 0) :
    (hubModes p m)⁻¹ = hubModes p⁻¹ m⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [hubModes_mul, mul_inv_cancel₀ hp, mul_inv_cancel₀ hm, hubModes_one]

private theorem hubModes_trace (p m : ℝ) : trace (hubModes p m) = p + m := by
  simp [Matrix.trace, Matrix.diag, hubModes]
  ring

/-- The two inverse rows of the full precision, including every unselected leaf. -/
theorem hubPrecision_covariance_rows {t h : ℝ} {N : ℕ} (ht : 0 < t) (ht' : t < 1)
    (hh : 0 < h) (hht : h < t / 4) (hN : 0 < N) :
    let p := (1 + t - h - h * t)⁻¹
    let m := (1 - t + h)⁻¹
    (hubPrecision t h N)⁻¹.submatrix Sum.inl id =
      fromCols (hubModes p m) (of fun _ (_ : Fin N) => -t * p / 2) := by
  let P := hubPrecision t h N
  let p := (1 + t - h - h * t)⁻¹
  let m := (1 - t + h)⁻¹
  let Z := fromCols (hubModes p m) (of fun _ (_ : Fin N) => -t * p / 2)
  have hP : P.PosDef := hubPrecision_posDef ht ht' hh hht hN
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpden : 0 < 1 + t - h - h * t := by
    nlinarith [mul_pos hh (sub_pos.mpr ht')]
  have hmden : 0 < 1 - t + h := by linarith
  have hl : Z * P = (1 : Matrix (Fin 2 ⊕ Fin N) (Fin 2 ⊕ Fin N) ℝ).submatrix Sum.inl id := by
    let U : Matrix (Fin 2) (Fin N) ℝ := of fun _ _ => h / N
    let V : Matrix (Fin N) (Fin 2) ℝ := of fun _ _ => h / N
    let D : Matrix (Fin N) (Fin N) ℝ := diagonal fun _ => 2 * h / (t * N)
    let T : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => if i = j then 1 else t - h
    let Y : Matrix (Fin 2) (Fin N) ℝ := of fun _ _ => -t * p / 2
    change fromCols (hubModes p m) Y * fromBlocks T U V D = _
    rw [fromCols_mul_fromBlocks]
    have hT : T = hubModes (1 + t - h) (1 - t + h) := by
      ext i j
      by_cases hij : i = j <;> (simp [T, hubModes, hij]; try ring)
    have hYV : Y * V = hubModes (-t * p * h) 0 := by
      ext i j
      have hcancel : (N : ℝ) * (h / N) = h := by field_simp
      by_cases hij : i = j <;> simp [Y, V, hubModes, Matrix.mul_apply, hij]
      all_goals
        calc
          (N : ℝ) * (-(t * p) / 2 * (h / N)) = (-t * p / 2) * ((N : ℝ) * (h / N)) := by ring
          _ = _ := by rw [hcancel]; ring
    have hleft : hubModes p m * T + Y * V = 1 := by
      rw [hT, hYV, hubModes_mul, hubModes_add, add_zero, ← hubModes_one]
      have hp : p * (1 + t - h) + -t * p * h = 1 := by
        calc
          _ = p * (1 + t - h - h * t) := by ring
          _ = _ := inv_mul_cancel₀ hpden.ne'
      rw [hp, show m * (1 - t + h) = 1 from inv_mul_cancel₀ hmden.ne']
    have hright : hubModes p m * U + Y * D = 0 := by
      ext i j
      rw [Matrix.add_apply, show (Y * D) i j = Y i j * (2 * h / (t * N)) from
        Matrix.mul_diagonal _ _ _ _, Matrix.mul_apply]
      fin_cases i <;> simp [U, Y, hubModes, Fin.sum_univ_two] <;>
        field_simp [ht.ne', hNr] <;> ring
    rw [hleft, hright]
    ext i j
    cases j with
    | inl j => simp [one_apply]
    | inr j => simp
  change P⁻¹.submatrix Sum.inl id = Z
  have hinv := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2 ⊕ Fin N) ℝ => M * P⁻¹) hl
  change (Z * P) * P⁻¹ = ((1 : Matrix (Fin 2 ⊕ Fin N) (Fin 2 ⊕ Fin N) ℝ).submatrix
    Sum.inl (Equiv.refl _)) * P⁻¹ at he
  rw [Matrix.mul_assoc, hinv, Matrix.mul_one, Matrix.one_submatrix_mul] at he
  exact he.symm

/-- The selected indices consist of the two hubs, leaving all leaves unselected. -/
def hubSet (N : ℕ) : Set (Fin 2 ⊕ Fin N) := Set.range Sum.inl

private noncomputable def leafEquiv (N : ℕ) : Fin N ≃ ↥((hubSet N)ᶜ : Set (Fin 2 ⊕ Fin N)) :=
  Equiv.ofBijective (fun i => ⟨Sum.inr i, by simp [hubSet]⟩) (by
    constructor
    · intro i j h
      exact Sum.inr_injective (congrArg Subtype.val h)
    · rintro ⟨i, hi⟩
      cases i with
      | inl j => exact (hi ⟨j, rfl⟩).elim
      | inr j => exact ⟨j, rfl⟩)

set_option maxHeartbeats 800000 in
/-- Exact whole-trace joint and summed singleton gains for the two hubs. -/
theorem hubPrecision_gains {t h : ℝ} {N : ℕ} (ht : 0 < t) (ht' : t < 1)
    (hh : 0 < h) (hht : h < t / 4) (hN : 0 < N) :
    let P := hubPrecision t h N
    let p := (1 + t - h - h * t)⁻¹
    let m := (1 - t + h)⁻¹
    let l := 1 + (N : ℝ) * t ^ 2 / 2
    residualGain P (hubSet N) = l * p + m ∧
      residualGain P {Sum.inl 0} + residualGain P {Sum.inl 1} =
        2 * (l * p ^ 2 + m ^ 2) / (p + m) := by
  let P := hubPrecision t h N
  let p := (1 + t - h - h * t)⁻¹
  let m := (1 - t + h)⁻¹
  let l := 1 + (N : ℝ) * t ^ 2 / 2
  let Y : Matrix (Fin 2) (Fin N) ℝ := of fun _ _ => -t * p / 2
  have hP : P.PosDef := hubPrecision_posDef ht ht' hh hht hN
  have hp : 0 < p := inv_pos.2 (by nlinarith [mul_pos hh (sub_pos.mpr ht')])
  have hm : 0 < m := inv_pos.2 (by linarith)
  have hZ : P⁻¹.submatrix Sum.inl id = fromCols (hubModes p m) Y :=
    hubPrecision_covariance_rows ht ht' hh hht hN
  have hH : P⁻¹.toBlocks₁₁ = hubModes p m := by
    ext i j
    exact congrFun (congrFun hZ i) (Sum.inl j)
  have hHsym : (hubModes p m)ᴴ = hubModes p m := by
    ext i j
    by_cases hij : i = j <;> simp [hubModes, hij, Ne.symm, conjTranspose_apply]
  have hBY : Y * Yᴴ = hubModes ((N : ℝ) * t ^ 2 / 2 * (p * p)) 0 := by
    ext i j
    by_cases hij : i = j <;> simp [Y, Matrix.mul_apply, hubModes, hij] <;> ring
  have hB : (P⁻¹ * P⁻¹).submatrix Sum.inl Sum.inl = hubModes (l * p ^ 2) (m ^ 2) := by
    rw [← covariance_row_gram P⁻¹ hP.inv.isHermitian, hZ, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows, hHsym, hubModes_mul, hBY, hubModes_add, add_zero]
    congr 1 <;> dsimp [l] <;> ring
  have hJ := covariance_bundle_identity hP.inv
  change trace P⁻¹ - trace ((P⁻¹)⁻¹.toBlocks₂₂)⁻¹ =
    trace (P⁻¹.toBlocks₁₁⁻¹ * (P⁻¹.submatrix Sum.inl id * (P⁻¹.submatrix Sum.inl id)ᴴ)) at hJ
  rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit),
    hH, covariance_row_gram _ hP.inv.isHermitian, hB, hubModes_inv hp.ne' hm.ne', hubModes_mul,
    hubModes_trace] at hJ
  have hleaf : inverseTrace P (hubSet N)ᶜ = trace P.toBlocks₂₂⁻¹ :=
    inverseTrace_eq_reindex P (leafEquiv N)
  change residualGain P (hubSet N) = l * p + m ∧
    residualGain P {Sum.inl 0} + residualGain P {Sum.inl 1} = 2 * (l * p ^ 2 + m ^ 2) / (p + m)
  constructor
  · unfold residualGain
    rw [hleaf, hJ]
    field_simp [hp.ne', hm.ne']
  · rw [residualGain_singleton hP, residualGain_singleton hP]
    have hHd (i : Fin 2) : P⁻¹ (Sum.inl i) (Sum.inl i) = (p + m) / 2 := by
      simpa [hubModes] using congrFun (congrFun hH i) i
    have hBd (i : Fin 2) : (P⁻¹ * P⁻¹) (Sum.inl i) (Sum.inl i) = (l * p ^ 2 + m ^ 2) / 2 := by
      simpa [hubModes] using congrFun (congrFun hB i) i
    rw [hHd, hHd, hBd, hBd]
    field_simp [(add_pos hp hm).ne']
    ring

/-- At exact fixed `q = theta = t`, the actual full-trace two-hub ratio
is within any prescribed positive tolerance of the lower bound. -/
theorem sharp_fixed_margin_hub_witness {t delta : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hdelta : 0 < delta) :
    ∃ (h : ℝ) (N : ℕ), 0 < h ∧ h < t / 4 ∧ 0 < N ∧
      let P := hubPrecision t h N
      P.PosDef ∧ ‖interaction P‖ = t ∧ rowDominance P = t ∧
      0 < residualGain P (hubSet N) ∧
      (residualGain P {Sum.inl 0} + residualGain P {Sum.inl 1}) /
        residualGain P (hubSet N) < 1 - t + delta := by
  obtain ⟨h, hh, hht, N, hN, hnear⟩ := hubQuotient_approaches_margin ht ht' hdelta
  let P := hubPrecision t h N
  let p := (1 + t - h - h * t)⁻¹
  let m := (1 - t + h)⁻¹
  let l := 1 + (N : ℝ) * t ^ 2 / 2
  have hg : residualGain P (hubSet N) = l * p + m ∧
      residualGain P {Sum.inl 0} + residualGain P {Sum.inl 1} =
        2 * (l * p ^ 2 + m ^ 2) / (p + m) := hubPrecision_gains ht ht' hh hht hN
  have hp : 0 < p := inv_pos.2 (by nlinarith [mul_pos hh (sub_pos.mpr ht')])
  have hm : 0 < m := inv_pos.2 (by linarith)
  have hl : 0 < l := by dsimp [l]; positivity
  have hpos : 0 < residualGain P (hubSet N) := by
    rw [hg.1]
    exact add_pos (mul_pos hl hp) hm
  refine ⟨h, N, hh, hht, hN, hubPrecision_posDef ht ht' hh hht hN,
    hubPrecision_interaction_eq ht ht' hh hht hN, hubPrecision_rowDominance_eq ht ht' hh hht hN,
    hpos, ?_⟩
  change (residualGain P {Sum.inl 0} + residualGain P {Sum.inl 1}) /
    residualGain P (hubSet N) < 1 - t + delta
  rw [hg.1, hg.2, div_div]
  exact hnear

private theorem hub_sum_singletons {N : ℕ} (P : Matrix (Fin 2 ⊕ Fin N) (Fin 2 ⊕ Fin N) ℝ)
    [Fintype (hubSet N)] :
    (∑ i : hubSet N, residualGain P {i.val}) =
      residualGain P {Sum.inl 0} + residualGain P {Sum.inl 1} := by
  let e : Fin 2 ≃ hubSet N := Equiv.ofInjective Sum.inl Sum.inl_injective
  rw [← e.sum_comp, Fin.sum_univ_two]
  rfl

/-- A coefficient valid for all complete inverse-trace bundles in the chosen
fixed-parameter class. Either or both parameters can be constrained. -/
def UniformFixedMargin (t : ℝ) (fixQ fixTheta : Bool) (c : ℝ) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (P : Matrix n n ℝ), P.PosDef →
    (fixQ = true → ‖interaction P‖ = t) → (fixTheta = true → rowDominance P = t) →
    ∀ (k : Type) [Fintype k] [DecidableEq k] (e : k ↪ n) (A : Set k) [Fintype A] [DecidableEq A],
      let Q := P.submatrix e e
      c * residualGain Q A ≤ ∑ i : A, residualGain Q {i.val}

/-- The best uniform complete-trace coefficient is `1 - t` in each of the
three fixed-parameter classes. The joint class provides the upper witnesses. -/
theorem greatest_fixed_margin_certificate {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (fixQ fixTheta : Bool) (hfix : fixQ = true ∨ fixTheta = true) :
    IsGreatest {c | UniformFixedMargin t fixQ fixTheta c} (1 - t) := by
  constructor
  · intro n _ _ P hP hq hθ k _ _ e A _ _
    have hnorm : ‖interaction P‖ ≤ t := by
      rcases hfix with h | h
      · exact (hq h).le
      · exact (interaction_norm_le_rowDominance hP).trans (hθ h).le
    exact principal_inverse_trace_bundle_bound hP hnorm ht' e A
  · intro c hvalid
    by_contra! hc
    have hd : 0 < c - (1 - t) := sub_pos.mpr hc
    obtain ⟨h, N, _, _, _, hP, hq, hθ, hgain, hsmall⟩ := sharp_fixed_margin_hub_witness ht ht' hd
    let P := hubPrecision t h N
    classical
    letI : Fintype (hubSet N) := Fintype.ofFinite _
    have hb := hvalid (Fin 2 ⊕ Fin N) P hP (fun _ => hq) (fun _ => hθ)
      (Fin 2 ⊕ Fin N) (Function.Embedding.refl _) (hubSet N)
    change c * residualGain P (hubSet N) ≤ ∑ i : hubSet N, residualGain P {i.val} at hb
    rw [hub_sum_singletons P] at hb
    have he : 1 - t + (c - (1 - t)) = c := by ring
    rw [he] at hsmall
    have hcontra := (div_lt_iff₀ hgain).mp hsmall
    exact (not_lt_of_ge hb) hcontra

/-- The union of the actual nonempty bundle-ratio spectra over one
fixed-parameter class. Taking the infimum commutes with taking the minima
of the finite nonempty spectra for each matrix. -/
def fixedMarginBundleRatios (t : ℝ) (fixQ fixTheta : Bool) : Set ℝ :=
  {r | ∃ (n : Type) (fn : Fintype n) (dn : DecidableEq n),
    letI := fn; letI := dn
    ∃ P : Matrix n n ℝ, P.PosDef ∧
      (fixQ = true → ‖interaction P‖ = t) ∧ (fixTheta = true → rowDominance P = t) ∧
    ∃ (k : Type) (fk : Fintype k) (dk : DecidableEq k) (e : k ↪ n) (A : Set k)
      (fa : Fintype A) (da : DecidableEq A),
      letI := fk; letI := dk; letI := fa; letI := da
      let Q := P.submatrix e e
      Nonempty A ∧ r = (∑ i : A, residualGain Q {i.val}) / residualGain Q A }

/-- The infimum of the complete inverse-trace bundle ratios is `1 - t`
in every fixed-parameter regime, simultaneously with the sharp certificate. -/
theorem inf_fixed_margin_bundle_ratios {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (fixQ fixTheta : Bool) (hfix : fixQ = true ∨ fixTheta = true) :
    sInf (fixedMarginBundleRatios t fixQ fixTheta) = 1 - t := by
  have hvalid := (greatest_fixed_margin_certificate ht ht' fixQ fixTheta hfix).1
  let X := fixedMarginBundleRatios t fixQ fixTheta
  have hlower : 1 - t ∈ lowerBounds X := by
    intro r hr
    rcases hr with ⟨n, fn, dn, P, hP, hq, hθ, k, fk, dk, e, A, fa, da, ha, rfl⟩
    letI := fn; letI := dn; letI := fk; letI := dk; letI := fa; letI := da; letI := ha
    have hgain := residualGain_positive (hP.submatrix e.injective) A
    exact (le_div_iff₀ hgain).2 (hvalid n P hP hq hθ k e A)
  have hnear (delta : ℝ) (hd : 0 < delta) : ∃ r ∈ X, r < 1 - t + delta := by
    obtain ⟨h, N, _, _, _, hP, hq, hθ, hgain, hsmall⟩ := sharp_fixed_margin_hub_witness ht ht' hd
    let P := hubPrecision t h N
    classical
    letI : Fintype (hubSet N) := Fintype.ofFinite _
    let r := (residualGain P {Sum.inl 0} + residualGain P {Sum.inl 1}) / residualGain P (hubSet N)
    refine ⟨r, ?_, hsmall⟩
    refine ⟨_, inferInstance, inferInstance, P, hP, fun _ => hq, fun _ => hθ,
      _, inferInstance, inferInstance, Function.Embedding.refl _, hubSet N,
      inferInstance, inferInstance, ⟨⟨Sum.inl 0, ⟨0, rfl⟩⟩⟩, ?_⟩
    change r = (∑ i : hubSet N, residualGain P {i.val}) / residualGain P (hubSet N)
    rw [hub_sum_singletons]
  have hne : X.Nonempty := by
    obtain ⟨r, hr, _⟩ := hnear 1 zero_lt_one
    exact ⟨r, hr⟩
  apply le_antisymm
  · by_contra! he
    let delta := sInf X - (1 - t)
    obtain ⟨r, hr, hlt⟩ := hnear delta (sub_pos.mpr he)
    have hn : sInf X ≤ r := csInf_le ⟨1 - t, hlower⟩ hr
    linarith [show delta = sInf X - (1 - t) from rfl]
  · exact le_csInf hne hlower

/-- No finite nonempty bundle attains the positive-parameter infimum. -/
theorem fixed_margin_ratio_strict {t r : ℝ} (ht : 0 < t) (ht' : t < 1)
    {fixQ fixTheta : Bool} (hfix : fixQ = true ∨ fixTheta = true)
    (hr : r ∈ fixedMarginBundleRatios t fixQ fixTheta) : 1 - t < r := by
  rcases hr with ⟨n, fn, dn, P, hP, hq, hθ, k, fk, dk, e, A, fa, da, ha, rfl⟩
  letI := fn; letI := dn; letI := fk; letI := dk; letI := fa; letI := da; letI := ha
  have hn : ‖interaction P‖ ≤ t := by
    rcases hfix with h | h
    · exact (hq h).le
    · exact (interaction_norm_le_rowDominance hP).trans (hθ h).le
  exact (lt_div_iff₀ (residualGain_positive (hP.submatrix e.injective) A)).2
    (principal_inverse_trace_bundle_bound_strict hP hn ht ht' e A)

/-- At zero interaction (or zero dominance), every fixed-margin ratio is at
least one; the value one occurs already on one selected coordinate. -/
theorem inf_fixed_margin_bundle_ratios_zero (fixQ fixTheta : Bool)
    (hfix : fixQ = true ∨ fixTheta = true) : sInf (fixedMarginBundleRatios 0 fixQ fixTheta) = 1 := by
  let X := fixedMarginBundleRatios 0 fixQ fixTheta
  have hlower : 1 ∈ lowerBounds X := by
    intro r hr
    rcases hr with ⟨n, fn, dn, P, hP, hq, hθ, k, fk, dk, e, A, fa, da, ha, rfl⟩
    letI := fn; letI := dn; letI := fk; letI := dk; letI := fa; letI := da; letI := ha
    have hn : ‖interaction P‖ ≤ 0 := by
      rcases hfix with h | h
      · exact (hq h).le
      · exact (interaction_norm_le_rowDominance hP).trans (hθ h).le
    have h := principal_inverse_trace_bundle_bound hP hn zero_lt_one e A
    simpa using (le_div_iff₀ (residualGain_positive (hP.submatrix e.injective) A)).2 h
  have hOne : 1 ∈ X := by
    let P : Matrix Unit Unit ℝ := 1
    have hP : P.PosDef := Matrix.PosDef.one
    have hNorm : interaction P = 0 := by
      ext i j
      cases i; cases j
      simp [interaction, P]
    have hθ : rowDominance P = 0 := rowDominance_eq_of_common_rows P hP 0 (by simp)
      (by intro i; cases i; simp [Signing.offAbs])
    classical
    let A : Set Unit := {()}
    letI : Fintype A := Fintype.ofFinite A
    refine ⟨Unit, inferInstance, inferInstance, P, hP, fun _ => by simp [hNorm], fun _ => hθ,
      Unit, inferInstance, inferInstance, Function.Embedding.refl _, A, inferInstance, inferInstance,
      ⟨⟨(), Set.mem_singleton ()⟩⟩, ?_⟩
    exact (singleton_bundle_ratio_one hP ()).symm
  exact le_antisymm (csInf_le ⟨1, hlower⟩ hOne) (le_csInf ⟨1, hOne⟩ hlower)

end InverseTrace

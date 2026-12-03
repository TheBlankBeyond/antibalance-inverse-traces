import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Archimedean

namespace InverseTrace

/-- Two-mode expression appearing in the two-hub full-trace construction. -/
noncomputable def hubQuotient (l p m : ℝ) : ℝ :=
  2 * (l * p ^ 2 + m ^ 2) / ((p + m) * (l * p + m))

/-- Exact error between the finite leaf expression and its first limiting face. -/
theorem hubQuotient_sub_face {l p m : ℝ} (hl : 0 < l) (hp : 0 < p) (hm : 0 < m) :
    hubQuotient l p m - 2 * p / (p + m) =
      2 * m * (m - p) / ((p + m) * (l * p + m)) := by
  have hsum := add_pos hp hm
  have hden := add_pos (mul_pos hl hp) hm
  unfold hubQuotient
  field_simp
  ring

/-- At a fixed margin there are positive damping and a finite leaf count whose
two-mode expression is less than any prescribed tolerance above `1-t`. -/
theorem hubQuotient_approaches_margin {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ h : ℝ, 0 < h ∧ h < t / 4 ∧ ∃ N : ℕ, 0 < N ∧
      hubQuotient (1 + (N : ℝ) * t ^ 2 / 2)
        (1 + t - h - h * t)⁻¹ (1 - t + h)⁻¹ < 1 - t + delta := by
  let h := min (t / 8) (delta / 8)
  have hh : 0 < h := lt_min (by linarith) (by linarith)
  have hht : h < t / 4 := (min_le_left _ _).trans_lt (by linarith)
  have hhd : h ≤ delta / 8 := min_le_right _ _
  have hprod : h * t ≤ h := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr ht'.le)]
  have hA : 0 < 1 + t - h - h * t := by linarith
  have hB : 0 < 1 - t + h := by linarith
  let p := (1 + t - h - h * t)⁻¹
  let m := (1 - t + h)⁻¹
  have hp : 0 < p := inv_pos.mpr hA
  have hm : 0 < m := inv_pos.mpr hB
  have hface : 2 * p / (p + m) = (1 - t + h) / (1 - h * t / 2) := by
    have hs := add_pos hp hm
    have hc : 0 < 1 - h * t / 2 := by linarith
    apply (div_eq_div_iff hs.ne' hc.ne').2
    let a := 1 + t - h - h * t
    let b := 1 - t + h
    have hb : b ≠ 0 := hB.ne'
    have ha : a ≠ 0 := hA.ne'
    have hsum : a + b = 2 * (1 - h * t / 2) := by dsimp [a, b]; ring
    change 2 * a⁻¹ * (1 - h * t / 2) = b * (a⁻¹ + b⁻¹)
    calc
      _ = (a + b) * a⁻¹ := by rw [hsum]; ring
      _ = _ := by rw [add_comm a b]; field_simp
  have hface_lt : 2 * p / (p + m) < 1 - t + delta / 2 := by
    have hc : 0 < 1 - h * t / 2 := by linarith
    rw [hface]
    apply (div_lt_iff₀ hc).2
    have h1 : 0 ≤ (h - h*t) * (1 - t) :=
      mul_nonneg (sub_nonneg.mpr hprod) (by linarith)
    have h2 : 0 ≤ h * t * t := by positivity
    have h3 : 0 ≤ delta * (1 - h * t * 2) :=
      mul_nonneg hdelta.le (by linarith)
    nlinarith
  let c := (p + m) * (p * t ^ 2 / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  let d := delta / 2 * c
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (2 * m * (m - p) / d))
  have hNpos : (0 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNnat : 0 < N := by exact_mod_cast hNpos
  let l := 1 + (N : ℝ) * t ^ 2 / 2
  have hl : 0 < l := by dsimp [l]; positivity
  have hden : 0 < (p + m) * (l * p + m) := by positivity
  have hmain : 2 * m * (m - p) < (N : ℝ) * d :=
    (div_lt_iff₀ hd).1 ((le_max_right _ _).trans_lt hN)
  have hbound : (N : ℝ) * d ≤ delta / 2 * ((p + m) * (l * p + m)) := by
    have hid : delta / 2 * ((p + m) * (l * p + m)) - (N : ℝ) * d =
        delta / 2 * (p + m) ^ 2 := by dsimp [d, c, l]; ring
    have : 0 ≤ delta / 2 * (p + m) ^ 2 := by positivity
    linarith
  have herr : hubQuotient l p m - 2 * p / (p + m) < delta / 2 := by
    rw [hubQuotient_sub_face hl hp hm]
    exact (div_lt_iff₀ hden).2 (hmain.trans_le hbound)
  exact ⟨h, hh, hht, N, hNnat, by linarith⟩

end InverseTrace

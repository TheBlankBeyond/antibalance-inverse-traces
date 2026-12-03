import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite-budget greedy bound for a monotone set function. -/

namespace InverseTrace

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Every selected element is a maximizing unused singleton. All maximizing
choices are permitted. -/
def GreedySequence (f : Finset ι → ℝ) (k : ℕ) (S : ℕ → Finset ι) : Prop :=
  S 0 = ∅ ∧ ∀ t < k, ∃ j ∉ S t, S (t + 1) = insert j (S t) ∧
    ∀ i ∉ S t, f (insert i (S t)) - f (S t) ≤ f (insert j (S t)) - f (S t)

/-- `c` is a lower bound on the submodularity ratio. -/
def HasBundleRatio (f : Finset ι → ℝ) (c : ℝ) : Prop :=
  ∀ L A : Finset ι, Disjoint L A →
    c * (f (L ∪ A) - f L) ≤ ∑ i ∈ A, (f (insert i L) - f L)

/-- The finite-budget greedy factor. -/
noncomputable def greedyFactor (k : ℕ) (c : ℝ) : ℝ := 1 - (1 - c / k) ^ k

private theorem invBudget_le_one {c : ℝ} (hc : c ≤ 1) {k : ℕ} (hk : 0 < k) : c / k ≤ 1 := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  exact (div_le_iff₀ hk₀).mpr (by simpa using hc.trans hk₁)

/-- A greedy sequence achieves the exact finite-budget gain factor against
every comparator of size at most the same budget. -/
theorem greedy_gain_bound (f : Finset ι → ℝ) (hf : Monotone f) (hf₀ : f ∅ = 0)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hRatio : HasBundleRatio f c)
    {k : ℕ} (hk : 0 < k) {S : ℕ → Finset ι} (hGreedy : GreedySequence f k S)
    (O : Finset ι) (hO : O.card ≤ k) : greedyFactor k c * f O ≤ f (S k) := by
  let a : ℝ := 1 - c / k
  have ha : 0 ≤ a := sub_nonneg.mpr (invBudget_le_one hc₁ hk)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hstep (t : ℕ) (ht : t < k) : f O - f (S (t + 1)) ≤ a * (f O - f (S t)) := by
    obtain ⟨j, _, hnext, hmax⟩ := hGreedy.2 t ht
    let X := S t
    let A := O \ X
    let g := f (insert j X) - f X
    have hg : 0 ≤ g := sub_nonneg.mpr (hf (Finset.subset_insert j X))
    have hsub : O ⊆ X ∪ A := by
      intro i hi
      by_cases hs : i ∈ X
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hs⟩)
    have hcard : (A.card : ℝ) ≤ k := by
      exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : A ⊆ O)).trans hO
    have hb : c * (f O - f X) ≤ (k : ℝ) * g := calc
      c * (f O - f X) ≤ c * (f (X ∪ A) - f X) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hf hsub) _) hc₀
      _ ≤ ∑ i ∈ A, (f (insert i X) - f X) := hRatio X A Finset.disjoint_sdiff
      _ ≤ ∑ _i ∈ A, g := Finset.sum_le_sum fun i hi =>
        hmax i (Finset.mem_sdiff.mp hi).2
      _ = (A.card : ℝ) * g := by simp [nsmul_eq_mul]
      _ ≤ (k : ℝ) * g := mul_le_mul_of_nonneg_right hcard hg
    have hdiv : c / (k : ℝ) * (f O - f X) ≤ g := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hk₀).mpr
      simpa [mul_comm g] using hb
    rw [hnext]
    change f O - f (insert j X) ≤ (1 - c / (k : ℝ)) * (f O - f X)
    dsimp [g] at hdiv
    linarith only [hdiv]
  have hiter (t : ℕ) (ht : t ≤ k) : f O - f (S t) ≤ a ^ t * f O := by
    induction t with
    | zero => simp [hGreedy.1, hf₀]
    | succ t ih =>
      have ht' : t < k := Nat.lt_of_succ_le ht
      calc
        f O - f (S (t + 1)) ≤ a * (f O - f (S t)) := hstep t ht'
        _ ≤ a * (a ^ t * f O) := mul_le_mul_of_nonneg_left (ih ht'.le) ha
        _ = a ^ (t + 1) * f O := by rw [pow_succ]; ring
  have hfinal := hiter k le_rfl
  change (1 - a ^ k) * f O ≤ f (S k)
  linarith only [hfinal]

/-- The finite-budget factor is at least the exponential factor. -/
theorem exp_le_greedyFactor {k : ℕ} (hk : 0 < k) {c : ℝ} (hc₁ : c ≤ 1) :
    1 - Real.exp (-c) ≤ greedyFactor k c := by
  have hbase : 0 ≤ 1 - c / (k : ℝ) := sub_nonneg.mpr (invBudget_le_one hc₁ hk)
  have hpow := pow_le_pow_left₀ hbase (Real.one_sub_le_exp_neg (c / (k : ℝ))) k
  rw [← Real.exp_nat_mul] at hpow
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : (k : ℝ) * -(c / (k : ℝ)) = -c := by field_simp
  rw [he] at hpow
  exact sub_le_sub_left hpow 1

omit [DecidableEq ι] in
/-- The weaker exponential gain guarantee follows for a nonnegative
comparator gain. -/
theorem exponential_gain_of_greedyFactor {k : ℕ} (hk : 0 < k) {c opt chosen : ℝ}
    (hc₁ : c ≤ 1) (hOpt : 0 ≤ opt) (h : greedyFactor k c * opt ≤ chosen) :
    (1 - Real.exp (-c)) * opt ≤ chosen :=
  (mul_le_mul_of_nonneg_right (exp_le_greedyFactor hk hc₁) hOpt).trans h

omit [DecidableEq ι] in
/-- Conversion of a gain guarantee to the affine residual guarantee. -/
theorem affine_residual_of_gain (E : Finset ι → ℝ) {S O : Finset ι} (C : ℝ)
    (h : C * (E ∅ - E O) ≤ E ∅ - E S) :
    E S ≤ (1 - C) * E ∅ + C * E O := by
  linarith only [h]

/-- Greedy residual minimization under a bundle-ratio certificate gives the
affine bound relative to the unselected and comparator residuals. -/
theorem greedy_affine_residual (E : Finset ι → ℝ)
    (hf : Monotone (fun X => E ∅ - E X)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hRatio : HasBundleRatio (fun X => E ∅ - E X) c)
    {k : ℕ} (hk : 0 < k) {S : ℕ → Finset ι}
    (hGreedy : GreedySequence (fun X => E ∅ - E X) k S)
    (O : Finset ι) (hO : O.card ≤ k) :
    E (S k) ≤ (1 - greedyFactor k c) * E ∅ + greedyFactor k c * E O :=
  affine_residual_of_gain E _ <| greedy_gain_bound (fun X => E ∅ - E X) hf
    (sub_self _) hc₀ hc₁ hRatio hk hGreedy O hO

end InverseTrace

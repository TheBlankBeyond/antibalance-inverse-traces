import InverseTrace.Gains
import InverseTrace.Greedy

/-! Apply the finite-budget bound to the actual principal inverse-trace residual. -/

namespace InverseTrace

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse trace on the residual principal set. -/
noncomputable def nystromError (P : Matrix n n ℝ) (L : Finset n) : ℝ :=
  inverseTrace P ((L : Set n)ᶜ)

/-- The decrease in residual relative to choosing no columns. -/
noncomputable def nystromGain (P : Matrix n n ℝ) (L : Finset n) : ℝ :=
  nystromError P ∅ - nystromError P L

private theorem inverseTrace_univ (P : Matrix n n ℝ) :
    inverseTrace P Set.univ = trace P⁻¹ := by
  rw [inverseTrace_eq_reindex P (Equiv.Set.univ n).symm]
  rfl

private theorem inverseTrace_principal_set (P : Matrix n n ℝ) (R : Set n) (T : Set R) :
    inverseTrace (principal P R) T = inverseTrace P (Subtype.val '' T) := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  let e := Equiv.Set.image (Subtype.val : R → n) T Subtype.val_injective
  rw [inverseTrace_eq_reindex (principal P R) (Equiv.refl T), inverseTrace_eq_reindex P e]
  rfl

private theorem nystromError_sub (P : Matrix n n ℝ) (L A : Finset n) :
    let R := ((L : Set n)ᶜ : Set n)
    let T := (Subtype.val : R → n) ⁻¹' (A : Set n)
    letI : Fintype R := Fintype.ofFinite R
    letI : DecidableEq R := Classical.decEq R
    nystromError P L - nystromError P (L ∪ A) = residualGain (principal P R) T := by
  classical
  let R := ((L : Set n)ᶜ : Set n)
  let T := (Subtype.val : R → n) ⁻¹' (A : Set n)
  letI : Fintype R := Fintype.ofFinite R
  letI : DecidableEq R := Classical.decEq R
  have hr : Subtype.val '' Tᶜ = (((L ∪ A : Finset n) : Set n)ᶜ : Set n) := by
    ext x
    constructor
    · rintro ⟨v, hva, rfl⟩
      change (v : n) ∉ L ∪ A
      exact fun h => (Finset.mem_union.mp h).elim v.property hva
    · intro hx
      have hL : x ∉ L := fun h => hx (Finset.mem_union_left _ h)
      have hA : x ∉ A := fun h => hx (Finset.mem_union_right _ h)
      exact ⟨⟨x, hL⟩, hA, rfl⟩
  have hFull : inverseTrace P R = trace (principal P R)⁻¹ := by
    rw [inverseTrace_eq_reindex P (Equiv.refl R)]
    rfl
  change inverseTrace P R - inverseTrace P (((L ∪ A : Finset n) : Set n)ᶜ) = _
  unfold residualGain
  rw [inverseTrace_principal_set, hr, hFull]

private theorem residualGain_nonneg' {P : Matrix n n ℝ} (hP : P.PosDef) (A : Set n) :
    0 ≤ residualGain P A := by
  classical
  by_cases ha : A.Nonempty
  · letI : Nonempty A := ha.to_subtype
    letI : Fintype A := Fintype.ofFinite A
    exact (residualGain_positive hP A).le
  · have h : A = ∅ := Set.not_nonempty_iff_eq_empty.mp ha
    rw [h, residualGain, Set.compl_empty, inverseTrace_univ, sub_self]

theorem nystromGain_monotone {P : Matrix n n ℝ} (hP : P.PosDef) : Monotone (nystromGain P) := by
  classical
  intro L A hsub
  let R : Set n := (L : Set n)ᶜ
  letI : Fintype R := Fintype.ofFinite R
  letI : DecidableEq R := Classical.decEq R
  have hP' : (principal P R).PosDef := hP.submatrix Subtype.val_injective
  have h := residualGain_nonneg' hP' ((Subtype.val : R → n) ⁻¹' (A : Set n))
  rw [← nystromError_sub P L A, Finset.union_eq_right.mpr hsub] at h
  unfold nystromGain
  linarith only [h]

/-- The kernel-checked matrix ratio applies to the genuine gain on a disjoint
bundle after selecting a base. -/
theorem nystromGain_bundleRatio {P : Matrix n n ℝ} (hP : P.PosDef)
    {q : ℝ} (hnorm : ‖interaction P‖ ≤ q) (hq : q < 1) :
    HasBundleRatio (nystromGain P) (1 - q) := by
  classical
  intro L A hdis
  let R : Set n := (L : Set n)ᶜ
  let T : Set R := (Subtype.val : R → n) ⁻¹' (A : Set n)
  letI : Fintype R := Fintype.ofFinite R
  letI : DecidableEq R := Classical.decEq R
  letI : Fintype T := Fintype.ofFinite T
  let e : R ↪ n := ⟨Subtype.val, Subtype.val_injective⟩
  have hSub : nystromGain P (L ∪ A) - nystromGain P L =
      residualGain (principal P R) T := by
    rw [← nystromError_sub P L A]
    unfold nystromGain
    ring
  let f : ↥A ≃ T :=
    { toFun := fun i => ⟨⟨i.val, fun hi => (Finset.disjoint_left.mp hdis) hi i.property⟩, i.property⟩
      invFun := fun i => ⟨i.val.val, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hSingle (i : ↥A) :
      residualGain (principal P R) ({(f i).val} : Set R) =
        nystromGain P (insert i.val L) - nystromGain P L := by
    have hT : ((Subtype.val : R → n) ⁻¹' (({i.val} : Finset n) : Set n)) =
        ({(f i).val} : Set R) := by
      ext x
      change x.val ∈ ({i.val} : Finset n) ↔ x = (f i).val
      simp [f, Subtype.ext_iff]
    have hU : L ∪ ({i.val} : Finset n) = insert i.val L := by ext x; simp
    have h := nystromError_sub P L ({i.val} : Finset n)
    change nystromError P L - nystromError P (L ∪ ({i.val} : Finset n)) =
      residualGain (principal P R) ((Subtype.val : R → n) ⁻¹' (({i.val} : Finset n) : Set n)) at h
    rw [hU, hT] at h
    rw [← h]
    unfold nystromGain
    ring
  have hBound := principal_inverse_trace_bundle_bound hP hnorm hq e T
  change (1 - q) * residualGain (principal P R) T ≤
    ∑ i : T, residualGain (principal P R) ({i.val} : Set R) at hBound
  rw [← f.sum_comp (fun i : T => residualGain (principal P R) ({i.val} : Set R)),
    ← hSub] at hBound
  rw [Finset.sum_subtype A (fun _ => Iff.rfl)]
  simpa only [Function.comp_apply, hSingle] using hBound

/-- Finite-budget gain and affine residual guarantees at any valid interaction
upper bound below one. No choice is prescribed among equal maximizing gains. -/
theorem nystromGreedy_of_interaction {P : Matrix n n ℝ} (hP : P.PosDef)
    {q : ℝ} (hnorm : ‖interaction P‖ ≤ q) (hq : q < 1)
    {k : ℕ} (hk : 0 < k) {S : ℕ → Finset n} (hS : GreedySequence (nystromGain P) k S)
    (O : Finset n) (hO : O.card ≤ k) :
    greedyFactor k (1 - q) * nystromGain P O ≤ nystromGain P (S k) ∧
      nystromError P (S k) ≤ (1 - greedyFactor k (1 - q)) * nystromError P ∅ +
        greedyFactor k (1 - q) * nystromError P O := by
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans hnorm
  have hg := greedy_gain_bound (nystromGain P) (nystromGain_monotone hP)
    (sub_self _) (by linarith) (by linarith) (nystromGain_bundleRatio hP hnorm hq) hk hS O hO
  exact ⟨hg, affine_residual_of_gain (nystromError P) _ hg⟩

/-- The same gain and residual bounds at the matrix's strict diagonal-dominance
parameter. -/
theorem nystromGreedy_of_rowDominance {P : Matrix n n ℝ} (hP : P.PosDef)
    (hθ : rowDominance P < 1) {k : ℕ} (hk : 0 < k) {S : ℕ → Finset n}
    (hS : GreedySequence (nystromGain P) k S) (O : Finset n) (hO : O.card ≤ k) :
    greedyFactor k (1 - rowDominance P) * nystromGain P O ≤ nystromGain P (S k) ∧
      nystromError P (S k) ≤ (1 - greedyFactor k (1 - rowDominance P)) * nystromError P ∅ +
        greedyFactor k (1 - rowDominance P) * nystromError P O :=
  nystromGreedy_of_interaction hP (interaction_norm_le_rowDominance hP) hθ hk hS O hO

end InverseTrace

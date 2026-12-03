import InverseTrace.GraphMatrix
import InverseTrace.DominanceParameter
import InverseTrace.CycleWitness

open scoped BigOperators

namespace InverseTrace

open Signing

variable {V : Type*} [Fintype V]

private noncomputable def interiorAbs (U : Set V) (P : Matrix U U ℝ) (i j : V) : ℝ := by
  classical
  exact if hi : i ∈ U then if hj : j ∈ U then offAbs P ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

private theorem interiorAbs_sum (U : Set V) [Fintype U] (P : Matrix U U ℝ) {i : V}
    (hi : i ∈ U) : ∑ j, interiorAbs U P i j = ∑ j, offAbs P ⟨i, hi⟩ j := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j => j ∈ U), interiorAbs U P i j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ U <;> simp [interiorAbs, hi, hj]
    _ = ∑ j : U, interiorAbs U P i j.val := Finset.sum_subtype _ (by simp) _
    _ = _ := by simp [interiorAbs, hi]

omit [Fintype V] in
private theorem interiorAbs_le (S : Signing V) (U : Set V) (P : Matrix U U ℝ)
    (δ : ℝ) (i j : V) : interiorAbs U P i j ≤ offAbs (S.complete U P δ) i j := by
  classical
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
  · rw [S.offAbs_complete_interior U P δ hi hj]
    simp [interiorAbs, hi, hj]
  all_goals
    by_cases hij : i = j <;> simp [interiorAbs, hi, hj, offAbs, hij, abs_nonneg]

private theorem completion_rows_lt (S : Signing V) (U : Set V) [Fintype U]
    (P : Matrix U U ℝ) (δ scale : ℝ) (hδ : 0 < δ) (hscale : 0 ≤ scale)
    (hDiag : ∀ i, 1 ≤ P i i) (hRow : ∀ i, ∑ j, offAbs P i j ≤ scale * P i i) (i : V) :
    ∑ j, offAbs (S.complete U P δ) i j <
      (scale + Fintype.card V * δ) * S.complete U P δ i i := by
  classical
  have habs (j : V) : offAbs (S.complete U P δ) i j ≤ interiorAbs U P i j + δ := by
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · rw [S.offAbs_complete_interior U P δ hi hj]
      simp [interiorAbs, hi, hj, hδ.le]
    · simpa [interiorAbs, hi, hj] using S.offAbs_complete_le U P δ hδ.le (fun h => hj h.2)
    · simpa [interiorAbs, hi] using S.offAbs_complete_le U P δ hδ.le (fun h => hi h.1)
    · simpa [interiorAbs, hi] using S.offAbs_complete_le U P δ hδ.le (fun h => hi h.1)
  have hsum := Finset.sum_lt_sum (fun j _ => habs j) ⟨i, Finset.mem_univ i, by
    by_cases hi : i ∈ U <;> simp [offAbs, interiorAbs, hi, hδ]⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  refine hsum.trans_le ?_
  by_cases hi : i ∈ U
  · rw [interiorAbs_sum U P hi, S.complete_interior U P δ hi hi, add_mul]
    exact add_le_add (hRow _) (le_mul_of_one_le_right (by positivity) (hDiag _))
  · simp [interiorAbs, complete, exterior, hi, hscale]

/-- Prescribing the exterior magnitude `ε / |V|` for a block of exact dominance
`2ε` gives an exact rational completion with dominance in `[2ε,3ε)`. Its
principal four-point defects are preserved, including strict obstructions. -/
theorem rational_prescribed_exterior_margin [Nonempty V] (S : Signing V) (U : Set V)
    [Fintype U] (P : Matrix U U ℚ) (hR : (S.on U).Realizes P)
    (hPD : (ratReal P).PosDef) (hDiag : ∀ i, 1 ≤ P i i) (ε : ℚ)
    (hε : 0 < ε) (hεLarge : (ε : ℝ) ≤ 1 / 8) (hInner : rowDominance (ratReal P) = 2 * (ε : ℝ)) :
    let M := S.complete U P (ε / Fintype.card V)
    S.Realizes M ∧ (ratReal M).PosDef ∧
      2 * (ε : ℝ) ≤ rowDominance (ratReal M) ∧ rowDominance (ratReal M) < 3 * (ε : ℝ) ∧
      ∀ (B : Set U) (i j : U),
        fourPoint (ratReal M) (Subtype.val '' B) i j = fourPoint (ratReal P) B i j := by
  classical
  let δ : ℚ := ε / Fintype.card V
  let M : Matrix V V ℚ := S.complete U P δ
  let C : Matrix V V ℝ := S.complete U (ratReal P) (δ : ℝ)
  have hcast : ratReal M = C := ratReal_complete S U P δ
  change S.Realizes M ∧ (ratReal M).PosDef ∧ _
  rw [hcast]
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hc : 0 < Fintype.card V := Fintype.card_pos
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hD (i : U) : 1 ≤ ratReal P i i := by
    change 1 ≤ (P i i : ℝ)
    exact_mod_cast hDiag i
  have hScale : 0 ≤ 2 * (ε : ℝ) := by positivity
  have hRin : ∀ i, ∑ j, offAbs (ratReal P) i j ≤ (2 * (ε : ℝ)) * ratReal P i i :=
    (rowDominance_le_iff _ hPD _ hScale).mp hInner.le
  have hExact : (Fintype.card V : ℝ) * (δ : ℝ) = (ε : ℝ) := by
    have hc' : (Fintype.card V : ℚ) ≠ 0 := by positivity
    exact_mod_cast (show (Fintype.card V : ℚ) * δ = ε by dsimp [δ]; field_simp)
  have hRout (i : V) : ∑ j, offAbs C i j < 3 * (ε : ℝ) * C i i := by
    have hh := completion_rows_lt S U (ratReal P) (δ : ℝ) (2 * (ε : ℝ)) hδ' hScale hD hRin i
    rw [hExact, show 2 * (ε : ℝ) + (ε : ℝ) = 3 * (ε : ℝ) by ring] at hh
    exact hh
  have hCentry (a b : U) : C a b = ratReal P a b :=
    S.complete_interior U (ratReal P) (δ : ℝ) a.property b.property
  have hCdiag (i : V) : 0 < C i i := by
    by_cases hi : i ∈ U
    · rw [show C i i = ratReal P ⟨i, hi⟩ ⟨i, hi⟩ from hCentry ⟨i, hi⟩ ⟨i, hi⟩]
      exact zero_lt_one.trans_le (hD _)
    · simp [C, complete, exterior, hi]
  have hSym : ∀ i j, ratReal P i j = ratReal P j i := by
    intro i j
    simpa using congrFun (congrFun hPD.1.eq j) i
  have hPos : C.PosDef := posDef_of_strict_row_dominance C
    (S.complete_symmetric U (ratReal P) (δ : ℝ) hSym) (fun i =>
      (hRout i).trans_le (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 3 * (ε : ℝ) ≤ 1 by linarith only [hεLarge]) (hCdiag i).le))
  have hUpper := (rowDominance_lt_iff C hPos _ (by positivity)).mpr hRout
  have hCr := (rowDominance_le_iff C hPos _ (rowDominance_nonneg C)).mp le_rfl
  have hLower : 2 * (ε : ℝ) ≤ rowDominance C := by
    rw [← hInner]
    apply (rowDominance_le_iff _ hPD _ (rowDominance_nonneg C)).mpr
    intro a
    have ha := hCr a.val
    rw [hCentry a a] at ha
    exact (le_of_eq (interiorAbs_sum U (ratReal P) a.property).symm).trans
      ((Finset.sum_le_sum fun j _ => interiorAbs_le S U (ratReal P) (δ : ℝ) a j).trans ha)
  refine ⟨S.complete_realizes U P δ hδ hR, hPos, hLower, hUpper, ?_⟩
  intro B i j
  rw [← fourPoint_principal_image]
  congr 1
  ext a b
  exact hCentry a b

/-- The uniform canonical obstruction at each prescribed rational parameter.
The parameter is uniform in cycle length, and the dominance is attained exactly. -/
theorem rational_canonical_uniform_witness (m : ℕ) (ε : ℚ) (hε : 0 < ε)
    (hsmall : (ε : ℝ) ≤ 1 / 8) :
    ∃ P : Matrix (CycleIndex m) (CycleIndex m) ℚ,
      (ratReal P).PosDef ∧ rowDominance (ratReal P) = 2 * (ε : ℝ) ∧
      (∀ i j : CycleIndex m, i ≠ j →
        (P i j ≠ 0 ↔ canonicalCycleEdge i j) ∧ (0 < P i j ↔ canonicalCyclePositive i j)) ∧
      fourPoint (ratReal P) (cycleBase m) (.inl 0) (.inl 1) < 0 := by
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨hPD, hD, hSigns, _, _⟩ := cycleWitness_uniform m hε' hsmall
  refine ⟨cycleWitness m ε, ?_, ?_, ?_, ?_⟩
  · rwa [ratReal_cycleWitness]
  · rw [ratReal_cycleWitness]
    exact rowDominance_cycleWitness m hε' hsmall
  · intro i j hij
    have he : ((cycleWitness m ε i j : ℚ) : ℝ) = cycleWitness m (ε : ℝ) i j :=
      congrFun (congrFun (ratReal_cycleWitness m ε) i) j
    rw [← Rat.cast_ne_zero (α := ℝ), ← Rat.cast_pos (K := ℝ), he]
    exact hSigns i j hij
  · rwa [ratReal_cycleWitness]

end InverseTrace

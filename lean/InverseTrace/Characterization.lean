import InverseTrace.CycleTransfer
import InverseTrace.CycleWitness
import InverseTrace.DominanceParameter
import Mathlib.Data.Set.Card

open scoped BigOperators

namespace InverseTrace

open Signing

variable {V : Type*}

private theorem canonicalCyclePositive_iff {m : ℕ} (i j : CycleIndex m) :
    canonicalCyclePositive i j ↔ cycleClosingEdge i j := by
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [canonicalCyclePositive, cycleClosingEdge]
  all_goals simp [canonicalCyclePositive, cycleClosingEdge]

private theorem canonicalCycleEdge_iff {m : ℕ} (i j : CycleIndex m) :
    canonicalCycleEdge i j ↔ cycleClosingEdge i j ∨ cyclePathEdge i j := by
  rcases i with i | i <;> rcases j with j | j
  · simpa [canonicalCycleEdge, canonicalCyclePositive] using
      (canonicalCyclePositive_iff (m := m) (.inl i) (.inl j))
  · simp [canonicalCycleEdge, cycleClosingEdge, cyclePathEdge_endpoint_interior, eq_comm]
  · rw [cyclePathEdge_symm]
    simp [canonicalCycleEdge, cycleClosingEdge, cyclePathEdge_endpoint_interior, eq_comm]
  · simp [canonicalCycleEdge, cycleClosingEdge]

/-- A shortest bad cycle gives a rational positive-definite exact-support witness
at each positive relative-row tolerance, with base size its length minus two. -/
theorem exists_rational_witness_at_shortest_bad [Fintype V] (S : Signing V)
    {u : V} (p : S.Walk u u) (hShortest : p.IsShortestBad) (η : ℝ) (hη : 0 < η) :
    ∃ (M : Matrix V V ℚ) (B : Set V) (i j : V),
      S.Realizes M ∧ (ratReal M).PosDef ∧
      (∀ a, ∑ b, offAbs (ratReal M) a b < min 1 η * ratReal M a a) ∧
      i ≠ j ∧ i ∉ B ∧ j ∉ B ∧ fourPoint (ratReal M) B i j < 0 ∧
      B.ncard = p.length - 2 := by
  classical
  obtain ⟨m, f, s, hf, hLen, hEdges, hClosing, hPath⟩ :=
    p.indexed_induced_bad_cycle (p.isCycle_of_isShortestBad hShortest)
      (p.induced_of_isShortestBad hShortest) hShortest.1
  let scale : ℝ := min 1 η / 2
  have hMin : 0 < min (1 : ℝ) η := lt_min (by norm_num) hη
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hMargin : scale < min 1 η := by dsimp [scale]; linarith only [hMin]
  obtain ⟨Q, hQpos, hQDiag, hQRows, hQS, hQDef⟩ := exists_rational_cycle_witness m scale hScale
  have hQSymm (a b : CycleIndex m) : Q a b = Q b a := by
    have hh := congrFun (congrFun hQpos.1.eq b) a
    have hc : (Q a b : ℝ) = (Q b a : ℝ) := by simpa [ratReal] using hh
    exact_mod_cast hc
  have hQN (i j : CycleIndex m) (hij : i ≠ j) := (hQS i j hij).1
  have hFlagNe (i j : CycleIndex m) (hc : cycleClosingEdge i j) : i ≠ j := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun he => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj he)
    · exact fun he => (by decide : (1 : Fin 2) ≠ 0) (Sum.inl.inj he)
  obtain ⟨M, hM, hMP, hRows, hDef⟩ := transfer_rational_cycle_witness S f hf s
    hEdges hClosing hPath Q
    (fun i j hij => (hQN i j hij).trans (canonicalCycleEdge_iff i j))
    (fun i j hc => (hQS i j (hFlagNe i j hc)).2.mpr ((canonicalCyclePositive_iff i j).mpr hc))
    (fun i j hp => by
      have hij : i ≠ j := by
        intro h
        subst j
        rcases hp with hp | hp <;> omega
      have hne : Q i j ≠ 0 := (hQN i j hij).mpr ((canonicalCycleEdge_iff i j).mpr (.inr hp))
      have hNot : ¬ 0 < Q i j := fun hPos => cyclePathEdge_not_closing
        ((canonicalCyclePositive_iff i j).mp ((hQS i j hij).2.mp hPos)) hp
      exact lt_of_le_of_ne (le_of_not_gt hNot) hne)
    hQSymm hQDiag scale η hScale.le hMargin (fun i => (hQRows i).le) hQDef
  let B : Set V := Set.range (fun r : Fin (m + 1) => f (.inr r))
  refine ⟨M, B, f (.inl 0), f (.inl 1), hM, hMP, hRows, ?_, ?_, ?_, hDef, ?_⟩
  · intro h
    exact hFlagNe _ _ (.inl ⟨rfl, rfl⟩) (hf h)
  · rintro ⟨r, hr⟩
    have he := hf hr
    contradiction
  · rintro ⟨r, hr⟩
    have he := hf hr
    contradiction
  · have hf' : Function.Injective (fun r : Fin (m + 1) => f (.inr r)) :=
      fun _ _ he => Sum.inr.inj (hf he)
    have hC : B.ncard = m + 1 := by simpa [B] using Set.ncard_range_of_injective hf'
    omega

/-- Every non-antibalanced finite signed support admits arbitrarily strong
rational positive-definite exact-support obstructions. -/
theorem exists_rational_nonantibalanced_witness [Fintype V] (S : Signing V)
    (hS : ¬ S.Antibalanced) (η : ℝ) (hη : 0 < η) :
    ∃ (M : Matrix V V ℚ) (B : Set V) (i j : V),
      S.Realizes M ∧ (ratReal M).PosDef ∧
      (∀ a, ∑ b, offAbs (ratReal M) a b < min 1 η * ratReal M a a) ∧
      i ≠ j ∧ i ∉ B ∧ j ∉ B ∧ fourPoint (ratReal M) B i j < 0 := by
  obtain ⟨_, p, _, hp, _⟩ := S.exists_induced_bad_cycle hS
  obtain ⟨M, B, i, j, hM, hMP, hR, hij, hi, hj, hD, _⟩ :=
    exists_rational_witness_at_shortest_bad S p hp η hη
  exact ⟨M, B, i, j, hM, hMP, hR, hij, hi, hj, hD⟩

/-- A finite signed support is non-antibalanced exactly when positive-definite
rational witnesses exist at every positive relative-row tolerance. -/
theorem nonantibalanced_iff_rational_witness [Fintype V] (S : Signing V) :
    ¬ S.Antibalanced ↔ ∀ η : ℝ, 0 < η →
    ∃ (M : Matrix V V ℚ) (B : Set V) (i j : V), S.Realizes M ∧ (ratReal M).PosDef ∧
      (∀ a, ∑ b, offAbs (ratReal M) a b < min 1 η * ratReal M a a) ∧
      i ≠ j ∧ i ∉ B ∧ j ∉ B ∧ fourPoint (ratReal M) B i j < 0 := by
  refine ⟨exists_rational_nonantibalanced_witness S, ?_⟩
  intro h hs
  obtain ⟨M, B, i, j, hM, hMP, _, hij, hi, hj, hneg⟩ := h 1 (by norm_num)
  exact (not_lt_of_ge ((antibalanced_support_universally_supermodular S hs)
    (ratReal M) hMP hM.ratReal B i j hij hi hj)) hneg

/-- A finite signed support has supermodular principal inverse traces for every
real positive-definite exact-support realization exactly when it is antibalanced. -/
theorem universally_supermodular_iff_antibalanced [Finite V] (S : Signing V) :
    UniversalSupermodularity S ↔ S.Antibalanced := by
  classical
  letI := Fintype.ofFinite V
  refine ⟨?_, antibalanced_support_universally_supermodular S⟩
  intro h
  by_contra hn
  obtain ⟨M, B, i, j, hM, hMP, _, hij, hi, hj, hneg⟩ :=
    exists_rational_nonantibalanced_witness S hn 1 (by norm_num)
  exact (not_lt_of_ge (h (ratReal M) hMP hM.ratReal B i j hij hi hj)) hneg

/-- The characterization stated as the set-pair supermodularity inequality. -/
theorem universalSetPairs_iff_antibalanced [Finite V] (S : Signing V) :
    (∀ M : Matrix V V ℝ, M.PosDef → S.Realizes M →
      ∀ A B, inverseTrace M A + inverseTrace M B ≤
        inverseTrace M (A ∪ B) + inverseTrace M (A ∩ B)) ↔ S.Antibalanced := by
  rw [← universally_supermodular_iff_antibalanced]
  constructor
  · intro h M hM hMS
    exact (principalInverseTraceSupermodular_iff_setPairs M).mpr (h M hM hMS)
  · intro h M hM hMS
    exact (principalInverseTraceSupermodular_iff_setPairs M).mp (h M hM hMS)

/-- The rational obstruction equivalence stated with the scalar dominance parameter. -/
theorem nonantibalanced_iff_rational_witness_dominance [Fintype V] (S : Signing V) :
    ¬ S.Antibalanced ↔ ∀ η : ℝ, 0 < η →
    ∃ (M : Matrix V V ℚ) (B : Set V) (i j : V), S.Realizes M ∧ (ratReal M).PosDef ∧
      rowDominance (ratReal M) < min 1 η ∧ i ≠ j ∧ i ∉ B ∧ j ∉ B ∧ fourPoint (ratReal M) B i j < 0 := by
  rw [nonantibalanced_iff_rational_witness]
  constructor
  · intro h η hη
    obtain ⟨M, B, i, j, hM, hMP, hR, hij, hi, hj, hD⟩ := h η hη
    exact ⟨M, B, i, j, hM, hMP,
      (rowDominance_lt_iff _ hMP _ (lt_min (by norm_num) hη)).mpr hR, hij, hi, hj, hD⟩
  · intro h η hη
    obtain ⟨M, B, i, j, hM, hMP, hR, hij, hi, hj, hD⟩ := h η hη
    exact ⟨M, B, i, j, hM, hMP,
      (rowDominance_lt_iff _ hMP _ (lt_min (by norm_num) hη)).mp hR, hij, hi, hj, hD⟩

end InverseTrace

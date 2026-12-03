import InverseTrace.Characterization

namespace InverseTrace

variable {V : Type*} [Finite V]

/-- A strict four-point defect needs a base of size at least the shortest
bad-cycle length minus two. -/
theorem witness_base_card_lower (S : Signing V) {u : V} (p : S.Walk u u)
    (hp : p.IsShortestBad) (M : Matrix V V ℝ) (hM : M.PosDef) (hMS : S.Realizes M)
    (B : Set V) (i j : V) (hij : i ≠ j) (hi : i ∉ B) (hj : j ∉ B)
    (hDef : fourPoint M B i j < 0) : p.length - 2 ≤ B.ncard := by
  classical
  let U : Set V := insert i (insert j B)
  let C : Set U := Subtype.val ⁻¹' B
  let a : U := ⟨i, Set.mem_insert i _⟩
  let b : U := ⟨j, Set.mem_insert_of_mem i (Set.mem_insert j _)⟩
  have hCard (z : U) : z ∈ C ↔ z.val ∈ B := Iff.rfl
  have hImg : Subtype.val '' C = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hCard y).mp hy
    · intro hx
      exact ⟨⟨x, Set.mem_insert_of_mem i (Set.mem_insert_of_mem j hx)⟩, hx, rfl⟩
  have hMP : (principal M U).PosDef := hM.submatrix Subtype.val_injective
  have hRP : (S.on U).Realizes (principal M U) := by
    intro x y hxy
    exact hMS x y (fun he => hxy (Subtype.ext he))
  have hNeg : fourPoint (principal M U) C a b < 0 := by
    rw [fourPoint_principal_image, hImg]
    exact hDef
  have hNon : ¬ (S.on U).Antibalanced := by
    intro hAS
    have hh := antibalanced_support_universally_supermodular (S.on U) hAS
      (principal M U) hMP hRP C a b (fun h => hij (congrArg Subtype.val h)) hi hj
    exact (not_lt_of_ge hh) hNeg
  obtain ⟨w, q, hq, hqBad, _⟩ := (S.on U).exists_induced_bad_cycle hNon
  letI := Fintype.ofFinite U
  have hLength : q.vertices.length = q.length := by
    have hh := congrArg List.length q.ofFn_index
    simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_nil] at hh
    omega
  have hCardU : q.length ≤ U.ncard := by
    rw [← hLength, Set.ncard_eq_toFinset_card', Set.toFinset_card,
      ← List.toFinset_card_of_nodup hq.2]
    exact q.vertices.toFinset.card_le_univ
  have hMin : p.length ≤ q.length := by
    have hQQ := hp.2 w (Signing.Walk.toAmbient S q) (by simpa using hqBad.1)
    simpa using hQQ
  have hU : U.ncard = B.ncard + 2 := by
    have hni : i ∉ insert j B := fun h => (Set.mem_insert_iff.mp h).elim hij hi
    rw [show U = insert i (insert j B) from rfl, Set.ncard_insert_of_notMem hni,
      Set.ncard_insert_of_notMem hj]
  omega

/-- The least witness-base size is two less than the shortest bad-cycle length,
both among all real SPD realizations and among rational ones at each positive
dominance tolerance. -/
theorem shortestBad_minimum_witness_base [Fintype V] (S : Signing V) {u : V}
    (p : S.Walk u u) (hp : p.IsShortestBad) :
    IsLeast {k : ℕ | ∃ (M : Matrix V V ℝ) (B : Set V) (i j : V),
      S.Realizes M ∧ M.PosDef ∧ i ≠ j ∧ i ∉ B ∧ j ∉ B ∧
      fourPoint M B i j < 0 ∧ B.ncard = k} (p.length - 2) ∧
    ∀ η : ℝ, 0 < η → IsLeast {k : ℕ | ∃ (M : Matrix V V ℚ) (B : Set V) (i j : V),
      S.Realizes M ∧ (ratReal M).PosDef ∧ rowDominance (ratReal M) < min 1 η ∧
      i ≠ j ∧ i ∉ B ∧ j ∉ B ∧ fourPoint (ratReal M) B i j < 0 ∧ B.ncard = k} (p.length - 2) := by
  constructor
  · constructor
    · obtain ⟨M, B, i, j, hM, hMP, _, hij, hi, hj, hD, hN⟩ :=
        exists_rational_witness_at_shortest_bad S p hp 1 (by norm_num)
      exact ⟨ratReal M, B, i, j, hM.ratReal, hMP, hij, hi, hj, hD, hN⟩
    · rintro k ⟨M, B, i, j, hM, hMP, hij, hi, hj, hD, rfl⟩
      exact witness_base_card_lower S p hp M hMP hM B i j hij hi hj hD
  · intro η hη
    constructor
    · obtain ⟨M, B, i, j, hM, hMP, hr, hij, hi, hj, hD, hN⟩ :=
        exists_rational_witness_at_shortest_bad S p hp η hη
      have hΘ := (rowDominance_lt_iff _ hMP _ (lt_min (by norm_num) hη)).mpr hr
      exact ⟨M, B, i, j, hM, hMP, hΘ, hij, hi, hj, hD, hN⟩
    · rintro k ⟨M, B, i, j, hM, hMP, _, hij, hi, hj, hD, rfl⟩
      exact witness_base_card_lower S p hp (ratReal M) hMP hM.ratReal B i j hij hi hj hD

end InverseTrace

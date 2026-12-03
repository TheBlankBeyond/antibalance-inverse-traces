import InverseTrace.MatrixDefect
import InverseTrace.RowDominance
import InverseTrace.SetSupermodular

namespace InverseTrace

variable {V : Type*}

/-- Four-point supermodularity of the principal inverse trace. -/
def PrincipalInverseTraceSupermodular [Finite V] (M : Matrix V V ℝ) : Prop :=
  ∀ (U : Set V) (i j : V), i ≠ j → i ∉ U → j ∉ U → 0 ≤ fourPoint M U i j

/-- The finite four-point criterion is equivalent to supermodularity on all set pairs. -/
theorem principalInverseTraceSupermodular_iff_setPairs [Finite V] (M : Matrix V V ℝ) :
    PrincipalInverseTraceSupermodular M ↔
    ∀ A B, inverseTrace M A + inverseTrace M B ≤
      inverseTrace M (A ∪ B) + inverseTrace M (A ∩ B) :=
  (supermodular_iff_fourPoint (inverseTrace M)).symm

/-- Universal quantification over positive-definite realizations of one exact signing. -/
def UniversalSupermodularity [Finite V] (S : Signing V) : Prop :=
  ∀ M : Matrix V V ℝ, M.PosDef → S.Realizes M → PrincipalInverseTraceSupermodular M

/-- The real diagonal signature associated with a switching label. -/
def realSignature (s : V → Bool) (i : V) : ℝ :=
  if s i = true then -1 else 1

private theorem realSignature_sq (s : V → Bool) (i : V) :
    realSignature s i * realSignature s i = 1 := by
  cases hi : s i <;> norm_num [realSignature, hi]

theorem switch_offdiag_nonpos_of_realizes (S : Signing V) (M : Matrix V V ℝ)
    (hM : S.Realizes M) (s : V → Bool)
    (hs : ∀ ⦃i j⦄, S.edge i j → S.positive i j = Bool.xor (s i) (s j)) :
    ∀ i j, i ≠ j → switch (realSignature s) M i j ≤ 0 := by
  classical
  intro i j hij
  obtain ⟨hEdge, hSign⟩ := hM i j hij
  by_cases hE : S.edge i j
  · have hpos := hSign hE
    have hsij := hs hE
    cases hi : s i <;> cases hj : s j
    · simp [hi, hj] at hsij
      have hn : ¬ 0 < M i j := by simpa [hsij] using hpos
      simpa [switch, realSignature, hi, hj] using (le_of_not_gt hn)
    · have ht : S.positive i j = true := by simpa [hi, hj] using hsij
      have hneg : -(M i j) ≤ 0 := neg_nonpos.mpr (hpos.mpr ht).le
      simpa [switch, realSignature, hi, hj] using hneg
    · have ht : S.positive i j = true := by simpa [hi, hj] using hsij
      have hneg : -(M i j) ≤ 0 := neg_nonpos.mpr (hpos.mpr ht).le
      simpa [switch, realSignature, hi, hj] using hneg
    · simp [hi, hj] at hsij
      have hn : ¬ 0 < M i j := by simpa [hsij] using hpos
      simpa [switch, realSignature, hi, hj] using (le_of_not_gt hn)
  · have h0 : M i j = 0 := by
      by_contra hn
      exact hE (hEdge.mp hn)
    simp [switch, h0]

/-- The sufficiency direction of the signed-support characterization. -/
theorem antibalanced_support_universally_supermodular [Finite V] (S : Signing V)
    (hS : S.Antibalanced) : UniversalSupermodularity S := by
  classical
  letI := Fintype.ofFinite V
  intro M hM hMS U i j hij hi hj
  obtain ⟨s, hs⟩ := hS
  let d : V → ℝ := realSignature s
  have hd (k : V) : d k * d k = 1 := realSignature_sq s k
  exact fourPoint_switch_stieltjes_nonneg M hM d hd
    (switch_offdiag_nonpos_of_realizes S M hMS s hs) U i j hij hi hj

/-- Exterior completion preserves all four inverse traces defining an interior witness. -/
theorem completed_fourPoint_independent [Finite V] (S : Signing V) (U : Set V)
    (P : Matrix U U ℝ) (δ δ' : ℝ) {base : Set V} {i j : V}
    (hU : base ⊆ U) (hi : i ∈ U) (hj : j ∈ U) :
    fourPoint (S.complete U P δ) base i j =
      fourPoint (S.complete U P δ') base i j :=
  fourPoint_eq_of_agree hU hi hj (S.complete_agree U P δ δ')

private noncomputable def imageEquiv {W : Type*} (e : W ↪ V) (B : Set W) :
    B ≃ (e '' B : Set V) :=
  Equiv.ofBijective (fun x => ⟨e x.val, Set.mem_image_of_mem e x.property⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (e.injective (congrArg (fun z : ↑(e '' B) => z.val) h))
    · intro x
      obtain ⟨y, hy, he⟩ := x.property
      exact ⟨⟨y, hy⟩, Subtype.ext he⟩)

/-- Inverse traces agree under an injective relabeling onto the indexed subset. -/
theorem inverseTrace_submatrix_image {W : Type*} [Finite V] [Finite W]
    (M : Matrix V V ℝ) (e : W ↪ V) (B : Set W) :
    inverseTrace (M.submatrix e e) B = inverseTrace M (e '' B) := by
  classical
  letI := Fintype.ofFinite B
  rw [inverseTrace_eq_reindex M (imageEquiv e B),
    inverseTrace_eq_reindex (M.submatrix e e) (Equiv.refl B)]
  rfl

/-- Four-point defects agree under an injective relabeling of all witness indices. -/
theorem fourPoint_submatrix_image {W : Type*} [Finite V] [Finite W]
    (M : Matrix V V ℝ) (e : W ↪ V) (B : Set W) (i j : W) :
    fourPoint (M.submatrix e e) B i j = fourPoint M (e '' B) (e i) (e j) := by
  simp only [fourPoint, inverseTrace_submatrix_image, Set.image_insert_eq]

/-- Two successive principal restrictions are the restriction to the image. -/
theorem inverseTrace_principal_image [Finite V] (M : Matrix V V ℝ) (U : Set V) (B : Set U) :
    inverseTrace (principal M U) B = inverseTrace M (Subtype.val '' B) :=
  inverseTrace_submatrix_image M ⟨Subtype.val, Subtype.val_injective⟩ B

/-- A defect on a principal submatrix is exactly the defect on the corresponding
ambient base and endpoint indices. -/
theorem fourPoint_principal_image [Finite V] (M : Matrix V V ℝ) (U : Set V)
    (B : Set U) (i j : U) :
    fourPoint (principal M U) B i j = fourPoint M (Subtype.val '' B) i j := by
  simp only [fourPoint, inverseTrace_principal_image, Set.image_insert_eq]

/-- A rational signed witness with a strict row margin extends to a rational
positive-definite witness of the original support, with exactly the same defect. -/
theorem rational_exterior_witness [Fintype V] (S : Signing V) (U : Set V) [Fintype U]
    (P : Matrix U U ℚ) (hR : (S.on U).Realizes P) (hSymm : ∀ a b, P a b = P b a)
    (hDiag : ∀ a, 1 ≤ P a a) (scale η : ℝ)
    (hscale : 0 ≤ scale) (hMargin : scale < min 1 η)
    (hRows : ∀ a, ∑ b, Signing.offAbs (ratReal P) a b ≤ scale * ratReal P a a)
    (B : Set U) (i j : U) (hc : fourPoint (ratReal P) B i j < 0) :
    ∃ M : Matrix V V ℚ, S.Realizes M ∧ (ratReal M).PosDef ∧
      (∀ i, ∑ j, Signing.offAbs (ratReal M) i j < min 1 η * ratReal M i i) ∧
      fourPoint (ratReal M) (Subtype.val '' B) i j = fourPoint (ratReal P) B i j ∧
      fourPoint (ratReal M) (Subtype.val '' B) i j < 0 := by
  obtain ⟨M, hMS, hMP, hMR, hMatch⟩ := rational_exterior_completion S U P hR hSymm hDiag
    scale η hscale hMargin hRows
  refine ⟨M, hMS, hMP, hMR, ?_⟩
  have hEq : principal (ratReal M) U = ratReal P := by
    ext a b
    exact congrArg (fun q : ℚ => (q : ℝ)) (hMatch a b a.property b.property)
  have hDef := fourPoint_principal_image (ratReal M) U B i j
  rw [hEq] at hDef
  exact ⟨hDef.symm, hDef ▸ hc⟩

theorem Signing.Realizes.ratReal {S : Signing V} {P : Matrix V V ℚ} (hP : S.Realizes P) :
    S.Realizes (ratReal P) := by
  intro i j hij
  obtain ⟨hEdge, hSign⟩ := hP i j hij
  constructor
  · change ((P i j : ℝ) ≠ 0 ↔ S.edge i j)
    exact_mod_cast hEdge
  · intro he
    change 0 < (P i j : ℝ) ↔ S.positive i j = true
    exact_mod_cast hSign he

end InverseTrace

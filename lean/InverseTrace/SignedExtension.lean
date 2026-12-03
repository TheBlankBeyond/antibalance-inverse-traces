import InverseTrace.SignedGraphs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace InverseTrace.Signing

variable {V K : Type*} (S : Signing V)

/-- Exact off-diagonal edges and their signs; diagonals are specified separately. -/
def Realizes [Zero K] [LT K] (M : V → V → K) : Prop :=
  ∀ i j, i ≠ j →
    (M i j ≠ 0 ↔ S.edge i j) ∧
      (S.edge i j → (0 < M i j ↔ S.positive i j = true))

/-- The induced signed support on a subset. -/
def on (U : Set V) : Signing U where
  edge i j := S.edge i j
  edge_symm := S.edge_symm
  no_loop i := S.no_loop i
  positive i j := S.positive i j
  positive_symm i j := S.positive_symm i j

/-- A walk in an induced support is a walk of the ambient support. -/
def Walk.toAmbient {U : Set V} : ∀ {i j : U}, Walk (S.on U) i j → Walk S i j
  | _, _, .nil _ => .nil _
  | _, _, .step e p => .step e (Walk.toAmbient p)

@[simp] theorem Walk.toAmbient_length {U : Set V} {i j : U} (p : Walk (S.on U) i j) :
    (Walk.toAmbient S p).length = p.length := by
  induction p with
  | nil => rfl
  | step e p ih => simp [Walk.toAmbient, ih]

@[simp] theorem Walk.toAmbient_odd {U : Set V} {i j : U} (p : Walk (S.on U) i j) :
    (Walk.toAmbient S p).odd = p.odd := by
  induction p with
  | nil => rfl
  | step e p ih => simp [Walk.toAmbient, ih, on]

@[simp] theorem Walk.toAmbient_vertices {U : Set V} {i j : U} (p : Walk (S.on U) i j) :
    (Walk.toAmbient S p).vertices = p.vertices.map Subtype.val := by
  induction p with
  | nil => rfl
  | step e p ih => simp [Walk.toAmbient, ih]

variable [Ring K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Prescribed entries where at least one index is outside the witness block. -/
noncomputable def exterior (δ : K) (i j : V) : K := by
  classical
  exact if i = j then 1 else if S.edge i j then if S.positive i j then δ else -δ else 0

/-- Complete an induced principal block with signed exterior entries and unit
exterior diagonals. -/
noncomputable def complete (U : Set V) (P : U → U → K) (δ : K) (i j : V) : K := by
  classical
  exact if hi : i ∈ U then
    if hj : j ∈ U then P ⟨i, hi⟩ ⟨j, hj⟩ else S.exterior δ i j
  else S.exterior δ i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem complete_interior (U : Set V) (P : U → U → K) (δ : K)
    {i j : V} (hi : i ∈ U) (hj : j ∈ U) :
    S.complete U P δ i j = P ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  simp [complete, hi, hj]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem complete_agree (U : Set V) (P : U → U → K) (δ δ' : K) :
    ∀ i ∈ U, ∀ j ∈ U, S.complete U P δ i j = S.complete U P δ' i j := by
  intro i hi j hj
  rw [S.complete_interior U P δ hi hj, S.complete_interior U P δ' hi hj]

theorem exterior_realizes (δ : K) (hδ : 0 < δ) : S.Realizes (S.exterior δ) := by
  classical
  intro i j h
  by_cases hEdge : S.edge i j
  · cases hp : S.positive i j <;>
      simp [exterior, h, hEdge, hp, hδ.ne', hδ, not_lt.mpr (neg_nonpos.mpr hδ.le)]
  · simp [exterior, h, hEdge]

theorem complete_realizes (U : Set V) (P : U → U → K) (δ : K) (hδ : 0 < δ)
    (hP : (S.on U).Realizes P) : S.Realizes (S.complete U P δ) := by
  classical
  intro i j h
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · have hne : (⟨i, hi⟩ : U) ≠ ⟨j, hj⟩ := fun e => h (congrArg Subtype.val e)
      simpa [complete, on, hi, hj] using hP _ _ hne
    · simpa [complete, hi, hj] using S.exterior_realizes δ hδ i j h
  · simpa [complete, hi] using S.exterior_realizes δ hδ i j h

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem exterior_symmetric (δ : K) (i j : V) :
    S.exterior δ i j = S.exterior δ j i := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  · have hEdge : S.edge i j ↔ S.edge j i := ⟨S.edge_symm, S.edge_symm⟩
    have hji : j ≠ i := fun h => hij h.symm
    simp only [exterior, if_neg hij, if_neg hji, hEdge, S.positive_symm i j]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem complete_symmetric (U : Set V) (P : U → U → K) (δ : K)
    (hP : ∀ i j, P i j = P j i) :
    ∀ i j, S.complete U P δ i j = S.complete U P δ j i := by
  classical
  intro i j
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp [complete, hi, hj, hP, S.exterior_symmetric δ i j]

/-- The diagonal-free absolute entry used in row sums. -/
noncomputable def offAbs {W : Type*} (M : W → W → K) (i j : W) : K := by
  classical
  exact if i = j then 0 else |M i j|

theorem offAbs_nonneg {W : Type*} (M : W → W → K) (i j : W) :
    0 ≤ offAbs M i j := by
  classical
  by_cases hij : i = j <;> simp [offAbs, hij]

theorem offAbs_exterior_le (δ : K) (hδ : 0 ≤ δ) (i j : V) :
    offAbs (S.exterior δ) i j ≤ δ := by
  classical
  by_cases hij : i = j
  · simp [offAbs, hij, hδ]
  · by_cases hEdge : S.edge i j
    · cases hp : S.positive i j <;>
        simp [offAbs, exterior, hij, hEdge, hp, abs_of_nonneg hδ]
    · simp [offAbs, exterior, hij, hEdge, hδ]

omit [IsStrictOrderedRing K] in
theorem offAbs_complete_interior (U : Set V) (P : U → U → K) (δ : K)
    {i j : V} (hi : i ∈ U) (hj : j ∈ U) :
    offAbs (S.complete U P δ) i j = offAbs P ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  by_cases h : i = j <;> simp [offAbs, h, Subtype.ext_iff, S.complete_interior U P δ hi hj]

theorem offAbs_complete_le (U : Set V) (P : U → U → K) (δ : K)
    (hδ : 0 ≤ δ) {i j : V} (h : ¬ (i ∈ U ∧ j ∈ U)) :
    offAbs (S.complete U P δ) i j ≤ δ := by
  classical
  by_cases hi : i ∈ U
  · have hj : j ∉ U := fun hj => h ⟨hi, hj⟩
    simpa [offAbs, complete, hi, hj] using S.offAbs_exterior_le δ hδ i j
  · simpa [offAbs, complete, hi] using S.offAbs_exterior_le δ hδ i j

theorem complete_rows_le [Fintype V] (U : Set V) [Fintype U] (P : U → U → K)
    (δ scale : K) (hδ : 0 ≤ δ) (hscale : 0 ≤ scale)
    (hDiag : ∀ i, 1 ≤ P i i)
    (hRow : ∀ i, ∑ j, offAbs P i j ≤ scale * P i i) :
    ∀ i, ∑ j, offAbs (S.complete U P δ) i j ≤
      (scale + Fintype.card V * δ) * S.complete U P δ i i := by
  classical
  intro i
  by_cases hi : i ∈ U
  · let iU : U := ⟨i, hi⟩
    let interior (j : V) : K := if hj : j ∈ U then offAbs P iU ⟨j, hj⟩ else 0
    have rows : ∑ j, interior j = ∑ j, offAbs P iU j := by
      calc
        ∑ j, interior j = ∑ j ∈ Finset.univ.filter (fun j => j ∈ U), interior j := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ U <;> simp [interior, hj]
        _ = ∑ j : U, interior j.val := Finset.sum_subtype _ (by simp) interior
        _ = _ := by simp [interior]
    have outside (j : V) : offAbs (S.complete U P δ) i j ≤ interior j + δ := by
      by_cases hj : j ∈ U
      · rw [S.offAbs_complete_interior U P δ hi hj]
        simp [interior, hj, iU, hδ]
      · simpa [interior, hj] using S.offAbs_complete_le U P δ hδ (fun e => hj e.2)
    rw [S.complete_interior U P δ hi hi]
    calc
      ∑ j, offAbs (S.complete U P δ) i j ≤ ∑ j, (interior j + δ) := Finset.sum_le_sum (fun j _ => outside j)
      _ = (∑ j, offAbs P iU j) + Fintype.card V * δ := by simp [Finset.sum_add_distrib, rows]
      _ ≤ scale * P iU iU + Fintype.card V * δ := add_le_add (hRow iU) le_rfl
      _ ≤ (scale + Fintype.card V * δ) * P iU iU := by
        rw [add_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hδ) (hDiag iU))
  · have outside (j : V) : offAbs (S.complete U P δ) i j ≤ δ :=
      S.offAbs_complete_le U P δ hδ (fun e => hi e.1)
    rw [show S.complete U P δ i i = 1 by simp [complete, exterior, hi], mul_one]
    calc
      ∑ j, offAbs (S.complete U P δ) i j ≤ ∑ _ : V, δ := Finset.sum_le_sum (fun j _ => outside j)
      _ = Fintype.card V * δ := by simp [nsmul_eq_mul]
      _ ≤ scale + Fintype.card V * δ := le_add_of_nonneg_left hscale

end InverseTrace.Signing

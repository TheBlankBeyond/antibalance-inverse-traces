import InverseTrace.MatrixDefect
import InverseTrace.DominanceParameter

/-! A rational four-point obstruction on a cycle of every length at least three. -/

namespace InverseTrace

open Matrix
open scoped Matrix BigOperators

abbrev CycleIndex (m : ℕ) := Fin 2 ⊕ Fin (m + 1)

/-- Adjacency along the interior of a cycle after deleting the closing edge and
its two incident vertices. -/
abbrev pathNext {m : ℕ} (i j : Fin (m + 1)) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Unit diagonal and constant negative coupling along the interior path. -/
def cycleInterior {R : Type*} [Field R] (m : ℕ) (ε : R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun i j => if i = j then 1 else if pathNext i j then -ε else 0

def cycleCoupling {R : Type*} [Field R] (m : ℕ) (ε : R) : Matrix (Fin 2) (Fin (m + 1)) R :=
  pathCoupling 0 (Fin.last m) ε

noncomputable def cycleGram {R : Type*} [Field R] (m : ℕ) (ε : R) : Matrix (Fin 2) (Fin 2) R :=
  let B := cycleCoupling m ε
  let D := cycleInterior m ε
  B * D⁻¹ * D⁻¹ * Bᵀ

noncomputable def cycleTuning {R : Type*} [Field R] (m : ℕ) (ε : R) : R :=
  let K := cycleGram m ε
  K 0 1 / (2 + K 0 0 + K 1 1)

noncomputable def cycleEndpoints {R : Type*} [Field R] (m : ℕ) (ε : R) : Matrix (Fin 2) (Fin 2) R :=
  let B := cycleCoupling m ε
  let D := cycleInterior m ε
  let w := cycleTuning m ε
  !![1, w; w, 1] + B * D⁻¹ * Bᵀ

/-- The same rational expression defines the witness over either the rationals
or the reals. The two marked vertices are the endpoints of the closing edge. -/
noncomputable def cycleWitness {R : Type*} [Field R] (m : ℕ) (ε : R) :
    Matrix (CycleIndex m) (CycleIndex m) R :=
  let B := cycleCoupling m ε
  fromBlocks (cycleEndpoints m ε) B Bᵀ (cycleInterior m ε)

def cycleBase (m : ℕ) : Set (CycleIndex m) := Set.range Sum.inr

/-- The unsigned edge pattern in canonical cycle coordinates. -/
def canonicalCycleEdge {m : ℕ} : CycleIndex m → CycleIndex m → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => (if i = 0 then 0 else Fin.last m) = j
  | .inr i, .inl j => (if j = 0 then 0 else Fin.last m) = i
  | .inr i, .inr j => pathNext i j

/-- The canonical cycle has precisely one positive edge. -/
def canonicalCyclePositive {m : ℕ} : CycleIndex m → CycleIndex m → Prop
  | .inl i, .inl j => i ≠ j
  | _, _ => False

private theorem cycleInterior_symm (m : ℕ) (ε : ℝ) (i j : Fin (m + 1)) :
    cycleInterior m ε i j = cycleInterior m ε j i := by
  by_cases he : i = j
  · subst j
    rfl
  have he' : j ≠ i := Ne.symm he
  by_cases hn : pathNext i j
  · have hn' : pathNext j i := hn.symm
    simp [cycleInterior, he, he', hn, hn']
  · have hn' : ¬pathNext j i := fun h => hn h.symm
    simp [cycleInterior, he, he', hn, hn']

private theorem cycleInterior_posDef (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hsize : (m + 1 : ℝ) * ε < 1) : (cycleInterior m ε).PosDef := by
  apply posDef_of_strict_row_dominance _ (cycleInterior_symm m ε)
  intro i
  have h (j : Fin (m + 1)) : Signing.offAbs (cycleInterior m ε) i j ≤ ε := by
    by_cases he : i = j
    · simp [Signing.offAbs, he, hε.le]
    by_cases hn : pathNext i j
    · simp [Signing.offAbs, cycleInterior, he, hn, abs_of_pos hε]
    · simp [Signing.offAbs, cycleInterior, he, hn, hε.le]
  calc
    ∑ j, Signing.offAbs (cycleInterior m ε) i j ≤ ∑ _j : Fin (m + 1), ε :=
      Finset.sum_le_sum (fun j _ => h j)
    _ = (m + 1 : ℝ) * ε := by simp [nsmul_eq_mul]
    _ < cycleInterior m ε i i := by simpa [cycleInterior] using hsize

private theorem cycleInterior_nonpos (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (i j : Fin (m + 1)) (hij : i ≠ j) : cycleInterior m ε i j ≤ 0 := by
  by_cases hn : pathNext i j <;> simp [cycleInterior, hij, hn, hε.le]

private theorem cycleInterior_negative_step (m : ℕ) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    cycleInterior m ε i.succ i.castSucc < 0 := by
  have hne : i.succ ≠ i.castSucc := by
    intro he
    have hn := congrArg Fin.val he
    simp at hn
  have hn : pathNext i.succ i.castSucc := Or.inr rfl
  simp [cycleInterior, hne, hn, hε]

private theorem cycleWitness_posDef_and_exact_defect_of_interior (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hInterior : (cycleInterior m ε).PosDef) :
    let w := cycleTuning m ε
    let β := cycleGram m ε 0 1
    (cycleWitness m ε).PosDef ∧
      fourPoint (cycleWitness m ε) (cycleBase m) (Sum.inl 0) (Sum.inl 1) =
        -(w * β) / (1 - w ^ 2) ∧ -(w * β) / (1 - w ^ 2) < 0 := by
  let B := cycleCoupling m ε
  let D := cycleInterior m ε
  have hD : D.PosDef := hInterior
  have hβ := path_correction_pos hD (cycleInterior_nonpos m hε)
    (id : Fin (m + 1) → Fin (m + 1)) (cycleInterior_negative_step m hε) hε
  have ht := tuned_block_witness B D hD hβ
  simp only [conjTranspose_eq_transpose_of_trivial] at ht
  change (cycleWitness m ε).PosDef ∧
    ((cycleWitness m ε)⁻¹).trace -
      ((keepEndpoint 0 (cycleEndpoints m ε) B Bᵀ D)⁻¹).trace -
      ((keepEndpoint 1 (cycleEndpoints m ε) B Bᵀ D)⁻¹).trace + (D⁻¹).trace = _ ∧ _ at ht
  refine ⟨ht.1, ?_, ht.2.2⟩
  unfold cycleWitness cycleBase
  rw [fourPoint_fromBlocks]
  exact ht.2.1

private theorem cycleWitness_posDef_and_defect_of_interior (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hInterior : (cycleInterior m ε).PosDef) :
    (cycleWitness m ε).PosDef ∧
      fourPoint (cycleWitness m ε) (cycleBase m) (Sum.inl 0) (Sum.inl 1) < 0 := by
  obtain ⟨hp, he, hn⟩ := cycleWitness_posDef_and_exact_defect_of_interior m hε hInterior
  exact ⟨hp, he.trans_lt hn⟩

theorem cycleWitness_posDef_and_defect (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hsize : (m + 1 : ℝ) * ε < 1) :
    (cycleWitness m ε).PosDef ∧
      fourPoint (cycleWitness m ε) (cycleBase m) (Sum.inl 0) (Sum.inl 1) < 0 :=
  cycleWitness_posDef_and_defect_of_interior m hε (cycleInterior_posDef m hε hsize)

private theorem cycleEndpoint_offdiag_pos (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hInterior : (cycleInterior m ε).PosDef) : 0 < cycleEndpoints m ε 0 1 := by
  let B := cycleCoupling m ε
  let D := cycleInterior m ε
  have hD : D.PosDef := hInterior
  have hK := path_correction_pos hD (cycleInterior_nonpos m hε)
    (id : Fin (m + 1) → Fin (m + 1)) (cycleInterior_negative_step m hε) hε
  have hGramEq : cycleGram m ε = (B * D⁻¹) * (B * D⁻¹)ᴴ := by
    simp only [cycleGram, ← conjTranspose_eq_transpose_of_trivial]
    change B * D⁻¹ * D⁻¹ * Bᴴ = _
    simp only [Matrix.conjTranspose_mul, hD.inv.1.eq, Matrix.mul_assoc]
  have hGramDiag (i : Fin 2) : 0 ≤ cycleGram m ε i i := by
    rw [hGramEq, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg ((B * D⁻¹) i k)
  have hw : 0 < cycleTuning m ε := by
    apply div_pos
    · simpa only [cycleGram, conjTranspose_eq_transpose_of_trivial] using hK
    · linarith [hGramDiag 0, hGramDiag 1]
  have hp : 0 ≤ (B * D⁻¹ * Bᵀ) 0 1 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ => mul_nonneg_of_nonpos_of_nonpos ?_ ?_
    · have h := pathCoupling_mul (0 : Fin (m + 1)) (Fin.last m) ε D⁻¹ 0 k
      change (B * D⁻¹) 0 k = _ at h
      rw [h]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
        (inverse_nonnegative_of_stieltjes hD (cycleInterior_nonpos m hε) _ _)
    · change B 1 k ≤ 0
      by_cases hk : Fin.last m = k <;> simp [B, cycleCoupling, pathCoupling, hk, hε.le]
  change 0 < cycleTuning m ε + (B * D⁻¹ * Bᵀ) 0 1
  exact add_pos_of_pos_of_nonneg hw hp

/-- Exact off-diagonal zero and sign pattern, including both orientations of edges. -/
private theorem cycleWitness_offdiag_pattern_of_interior (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hInterior : (cycleInterior m ε).PosDef) (i j : CycleIndex m) (hij : i ≠ j) :
    (cycleWitness m ε i j ≠ 0 ↔ canonicalCycleEdge i j) ∧
      (0 < cycleWitness m ε i j ↔ canonicalCyclePositive i j) := by
  have hsym := (cycleWitness_posDef_and_defect_of_interior m hε hInterior).1.isHermitian
  have hp : 0 < cycleWitness m ε (Sum.inl 0) (Sum.inl 1) :=
    cycleEndpoint_offdiag_pos m hε hInterior
  have hp' : 0 < cycleWitness m ε (Sum.inl 1) (Sum.inl 0) := by
    have he := congrFun (congrFun hsym.eq (Sum.inl 1)) (Sum.inl 0)
    have he' : cycleWitness m ε (Sum.inl 1) (Sum.inl 0) =
        cycleWitness m ε (Sum.inl 0) (Sum.inl 1) := by simpa using he.symm
    rwa [he']
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [canonicalCycleEdge, canonicalCyclePositive] using ⟨hp.ne', hp⟩
    · simpa [canonicalCycleEdge, canonicalCyclePositive] using ⟨hp'.ne', hp'⟩
    · exact (hij rfl).elim
  · by_cases he : (if i = 0 then 0 else Fin.last m) = j <;>
      simp [cycleWitness, cycleCoupling, pathCoupling, canonicalCycleEdge,
        canonicalCyclePositive, he, hε.le, hε.ne']
  · by_cases he : (if j = 0 then 0 else Fin.last m) = i <;>
      simp [cycleWitness, cycleCoupling, pathCoupling, canonicalCycleEdge,
        canonicalCyclePositive, he, hε.le, hε.ne']
  · have hne : i ≠ j := fun he => hij (congrArg Sum.inr he)
    by_cases he : pathNext i j <;>
      simp [cycleWitness, cycleInterior, canonicalCycleEdge, canonicalCyclePositive,
        hne, he, hε.le, hε.ne']

theorem cycleWitness_offdiag_pattern (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hsize : (m + 1 : ℝ) * ε < 1) (i j : CycleIndex m) (hij : i ≠ j) :
    (cycleWitness m ε i j ≠ 0 ↔ canonicalCycleEdge i j) ∧
      (0 < cycleWitness m ε i j ↔ canonicalCyclePositive i j) :=
  cycleWitness_offdiag_pattern_of_interior m hε (cycleInterior_posDef m hε hsize) i j hij

private theorem cycleWitness_diag_ge_one_of_interior (m : ℕ) {ε : ℝ}
    (hInterior : (cycleInterior m ε).PosDef) (i : CycleIndex m) : 1 ≤ cycleWitness m ε i i := by
  rcases i with i | i
  · have hD := hInterior
    have hp := hD.inv.posSemidef.mul_mul_conjTranspose_same (cycleCoupling m ε)
    have hdiag (p : Fin 2) : 0 ≤
        (cycleCoupling m ε * (cycleInterior m ε)⁻¹ * (cycleCoupling m ε)ᵀ) p p := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hp.diag_nonneg (i := p)
    fin_cases i
    · simpa [cycleWitness, cycleEndpoints] using hdiag 0
    · simpa [cycleWitness, cycleEndpoints] using hdiag 1
  · simp [cycleWitness, cycleInterior]

/-- Every diagonal in the witness is at least one, uniformly in the path length. -/
theorem cycleWitness_diag_ge_one (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hsize : (m + 1 : ℝ) * ε < 1) (i : CycleIndex m) : 1 ≤ cycleWitness m ε i i :=
  cycleWitness_diag_ge_one_of_interior m (cycleInterior_posDef m hε hsize) i

private theorem sum_path_forward {m : ℕ} (i : Fin (m + 1)) (ε : ℝ) :
    (∑ j : Fin (m + 1), if i.val + 1 = j.val then ε else 0) =
      if i = Fin.last m then 0 else ε := by
  split_ifs with hlast
  · apply Finset.sum_eq_zero
    intro j _
    subst i
    have h : ¬(m + 1 = j.val) := by omega
    simp [h]
  · have hbound : i.val + 1 < m + 1 := by
      have hne : i.val ≠ m := fun he => hlast (Fin.ext he)
      omega
    let k : Fin (m + 1) := ⟨i.val + 1, hbound⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro j _ hj
      have hn : ¬(i.val + 1 = j.val) := fun he => hj (Fin.ext he.symm)
      simp [hn]
    · simp

private theorem sum_path_backward {m : ℕ} (i : Fin (m + 1)) (ε : ℝ) :
    (∑ j : Fin (m + 1), if j.val + 1 = i.val then ε else 0) =
      if i = 0 then 0 else ε := by
  split_ifs with hzero
  · apply Finset.sum_eq_zero
    intro j _
    subst i
    simp
  · have hp : 0 < i.val := by
      have hne : i.val ≠ 0 := fun he => hzero (Fin.ext he)
      omega
    let k : Fin (m + 1) := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hk : k.val + 1 = i.val := by dsimp [k]; omega
      simp [hk]
    · intro j _ hj
      have hn : ¬(j.val + 1 = i.val) := by
        intro he
        apply hj
        apply Fin.ext
        dsimp [k]
        omega
      simp [hn]
    · simp

private theorem cycleInterior_rowSum {m : ℕ} (i : Fin (m + 1)) {ε : ℝ} (he : 0 ≤ ε) :
    (∑ j, Signing.offAbs (cycleInterior m ε) i j) =
      (if i = Fin.last m then 0 else ε) + (if i = 0 then 0 else ε) := by
  have hEntry (j : Fin (m + 1)) : Signing.offAbs (cycleInterior m ε) i j =
      (if i.val + 1 = j.val then ε else 0) + (if j.val + 1 = i.val then ε else 0) := by
    by_cases hij : i = j
    · subst j
      simp [Signing.offAbs]
    by_cases hf : i.val + 1 = j.val <;> by_cases hb : j.val + 1 = i.val
    · omega
    all_goals simp [Signing.offAbs, cycleInterior, pathNext, hij, hf, hb, abs_of_nonneg he]
  simp only [hEntry, Finset.sum_add_distrib, sum_path_forward, sum_path_backward]

private theorem cycleInterior_posDef_of_two_mul_lt_one (m : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 2 * ε < 1) : (cycleInterior m ε).PosDef := by
  apply posDef_of_strict_row_dominance _ (cycleInterior_symm m ε)
  intro i
  rw [cycleInterior_rowSum i hε]
  rw [show cycleInterior m ε i i = 1 by simp [cycleInterior]]
  split_ifs <;> linarith

private theorem cycleInterior_inverse_row_bound (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 8) (i : Fin (m + 1)) :
    ∑ j, (cycleInterior m ε)⁻¹ i j ≤ 4 / 3 := by
  let D := cycleInterior m ε
  let T := D⁻¹
  let H := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - D
  let s : Fin (m + 1) → ℝ := fun i => ∑ j, T i j
  have hD : D.PosDef := cycleInterior_posDef_of_two_mul_lt_one m hε.le (by linarith)
  have hT (i j : Fin (m + 1)) : 0 ≤ T i j :=
    inverse_nonnegative_of_stieltjes hD (cycleInterior_nonpos m hε) i j
  have hH (i j : Fin (m + 1)) : H i j = Signing.offAbs D i j := by
    by_cases hij : i = j
    · subst j
      simp [H, D, cycleInterior, Signing.offAbs]
    · have hp := cycleInterior_nonpos m hε i j hij
      change D i j ≤ 0 at hp
      simp [H, Signing.offAbs, hij, abs_of_nonpos hp]
  have hHn (i j : Fin (m + 1)) : 0 ≤ H i j := by
    rw [hH]
    by_cases hij : i = j <;> simp [Signing.offAbs, hij]
  have hHsum (i : Fin (m + 1)) : ∑ j, H i j ≤ 2 * ε := by
    simp only [hH, D, cycleInterior_rowSum i hε.le]
    split_ifs <;> linarith
  have he : T = 1 + H * T := by
    have hmul := Matrix.mul_nonsing_inv D (Matrix.isUnit_iff_isUnit_det D |>.mp hD.isUnit)
    change D * T = 1 at hmul
    simp [H, sub_mul, hmul]
  have heRow (i : Fin (m + 1)) : s i = 1 + ∑ l, H i l * s l := by
    change (∑ j, T i j) = _
    conv_lhs => rw [he]
    simp only [Matrix.add_apply, Finset.sum_add_distrib, Matrix.mul_apply, s, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j l => H i l * T l j)]
    simp [Matrix.one_apply]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have hskn : 0 ≤ s k := Finset.sum_nonneg fun j _ => hT k j
  have hprod : (∑ l, H k l * s l) ≤ (2 * ε) * s k := by
    calc
      (∑ l, H k l * s l) ≤ ∑ l, H k l * s k :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hk l (Finset.mem_univ l)) (hHn k l)
      _ = (∑ l, H k l) * s k := (Finset.sum_mul ..).symm
      _ ≤ (2 * ε) * s k := mul_le_mul_of_nonneg_right (hHsum k) hskn
  have hp : (2 * ε) * s k ≤ (1 / 4 : ℝ) * s k :=
    mul_le_mul_of_nonneg_right (by linarith) hskn
  have hkBound : s k ≤ 4 / 3 := by linarith [heRow k]
  exact (hk i (Finset.mem_univ i)).trans hkBound

private theorem cycleCoupling_sandwich (m : ℕ) (ε : ℝ)
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin 2) :
    (cycleCoupling m ε * T * (cycleCoupling m ε)ᵀ) i j =
      ε ^ 2 * T (if i = 0 then 0 else Fin.last m) (if j = 0 then 0 else Fin.last m) := by
  let a : Fin (m + 1) := if i = 0 then 0 else Fin.last m
  let b : Fin (m + 1) := if j = 0 then 0 else Fin.last m
  let B := cycleCoupling m ε
  change (B * T * Bᵀ) i j = ε ^ 2 * T a b
  have ha (k : Fin (m + 1)) : (B * T) i k = -ε * T a k :=
    pathCoupling_mul _ _ _ _ _ _
  have hb (k : Fin (m + 1)) : Bᵀ k j = if b = k then -ε else 0 := rfl
  rw [Matrix.mul_apply]
  simp only [ha, hb]
  have hprod (k : Fin (m + 1)) : (-ε * T a k) * (if b = k then -ε else 0) =
      if b = k then ε ^ 2 * T a b else 0 := by
    by_cases he : b = k
    · subst k
      simp
      ring
    · simp [he]
  calc
    _ = ∑ k : Fin (m + 1), if b = k then ε ^ 2 * T a b else 0 :=
      Finset.sum_congr rfl fun k _ => hprod k
    _ = _ := by simp [Finset.sum_ite_eq]

private theorem cycleEndpoint_offdiag_lt (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hs : ε ≤ 1 / 8) : cycleEndpoints m ε 0 1 < ε := by
  let B := cycleCoupling m ε
  let D := cycleInterior m ε
  let T := D⁻¹
  let c : ℝ := 4 / 3
  let K := cycleGram m ε
  have hD : D.PosDef := cycleInterior_posDef_of_two_mul_lt_one m hε.le (by linarith)
  have hT (i j : Fin (m + 1)) : 0 ≤ T i j :=
    inverse_nonnegative_of_stieltjes hD (cycleInterior_nonpos m hε) i j
  have hrow (i : Fin (m + 1)) : ∑ j, T i j ≤ c := cycleInterior_inverse_row_bound m hε hs i
  have hentry (i j : Fin (m + 1)) : T i j ≤ c :=
    (Finset.single_le_sum (f := fun l => T i l) (fun l _ => hT i l) (Finset.mem_univ j)).trans (hrow i)
  have hsq (i j : Fin (m + 1)) : (T * T) i j ≤ c ^ 2 := by
    rw [Matrix.mul_apply]
    calc
      (∑ k, T i k * T k j) ≤ ∑ k, T i k * c :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hentry k j) (hT i k)
      _ = (∑ k, T i k) * c := (Finset.sum_mul ..).symm
      _ ≤ c ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hrow i) (by positivity)
  have hK (i j : Fin 2) : K i j =
      ε ^ 2 * (T * T) (if i = 0 then 0 else Fin.last m) (if j = 0 then 0 else Fin.last m) := by
    change (B * T * T * Bᵀ) i j = _
    rw [Matrix.mul_assoc B T T]
    exact cycleCoupling_sandwich m ε (T * T) i j
  have hDiag (i : Fin 2) : 0 ≤ K i i := by
    rw [hK, Matrix.mul_apply]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => mul_nonneg (hT _ _) (hT _ _))
  have hβ : K 0 1 ≤ ε ^ 2 * c ^ 2 := by
    rw [hK]
    exact mul_le_mul_of_nonneg_left (hsq _ _) (sq_nonneg _)
  have hp : (B * T * Bᵀ) 0 1 ≤ ε ^ 2 * c := by
    rw [show (B * T * Bᵀ) 0 1 = ε ^ 2 * T 0 (Fin.last m) from cycleCoupling_sandwich m ε T 0 1]
    exact mul_le_mul_of_nonneg_left (hentry _ _) (sq_nonneg _)
  have hw : cycleTuning m ε ≤ ε ^ 2 * c ^ 2 / 2 := by
    change K 0 1 / (2 + K 0 0 + K 1 1) ≤ _
    have hden : (2 : ℝ) ≤ 2 + K 0 0 + K 1 1 := by linarith [hDiag 0, hDiag 1]
    apply (div_le_iff₀ (show 0 < 2 + K 0 0 + K 1 1 by linarith)).2
    have hh := mul_le_mul_of_nonneg_left hden (show 0 ≤ ε ^ 2 * c ^ 2 / 2 by positivity)
    exact hβ.trans (by convert hh using 1; ring)
  change cycleTuning m ε + (B * T * Bᵀ) 0 1 < ε
  dsimp [c] at hw hp
  nlinarith [mul_le_mul_of_nonneg_left hs hε.le]

private theorem cycleWitness_interiorRow {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (i : Fin (m + 1)) :
    ∑ j : CycleIndex m, Signing.offAbs (cycleWitness m ε) (Sum.inr i) j = 2 * ε := by
  have hEnd (j : Fin 2) : Signing.offAbs (cycleWitness m ε) (Sum.inr i) (Sum.inl j) =
      if (if j = 0 then 0 else Fin.last m) = i then ε else 0 := by
    have hne : (Sum.inr i : CycleIndex m) ≠ Sum.inl j := by simp
    by_cases h : (if j = 0 then 0 else Fin.last m) = i <;>
      simp [Signing.offAbs, hne, cycleWitness, cycleCoupling, pathCoupling, h, abs_of_nonneg hε]
  have hInt (j : Fin (m + 1)) : Signing.offAbs (cycleWitness m ε) (Sum.inr i) (Sum.inr j) =
      Signing.offAbs (cycleInterior m ε) i j := by
    by_cases h : i = j <;> simp [Signing.offAbs, cycleWitness, h]
  rw [Fintype.sum_sum_type]
  simp only [Fin.sum_univ_two, hEnd, hInt, cycleInterior_rowSum i hε]
  change (if (0 : Fin (m + 1)) = i then ε else 0) + (if Fin.last m = i then ε else 0) +
    ((if i = Fin.last m then 0 else ε) + (if i = 0 then 0 else ε)) = 2 * ε
  have hi' : (0 : Fin (m + 1)) = i ↔ i = 0 := eq_comm
  have hj' : Fin.last m = i ↔ i = Fin.last m := eq_comm
  simp only [hi', hj']
  split_ifs <;> ring

private theorem cycleWitness_endpointRow {m : ℕ} {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 8)
    (i : Fin 2) : ∑ j : CycleIndex m, Signing.offAbs (cycleWitness m ε) (Sum.inl i) j < 2 * ε := by
  let M := cycleWitness m ε
  have hD := cycleInterior_posDef_of_two_mul_lt_one m hε.le (by linarith)
  have hPos := cycleEndpoint_offdiag_pos m hε hD
  have hLt := cycleEndpoint_offdiag_lt m hε hs
  have hEq : M (Sum.inl 1) (Sum.inl 0) = M (Sum.inl 0) (Sum.inl 1) := by
    have hSym := (cycleWitness_posDef_and_defect_of_interior m hε hD).1.1.eq
    simpa using (congrFun (congrFun hSym (Sum.inl 0)) (Sum.inl 1))
  have hEnd : ∑ j : Fin (m + 1), Signing.offAbs M (Sum.inl i) (Sum.inr j) = ε := by
    have hEntry (j : Fin (m + 1)) : Signing.offAbs M (Sum.inl i) (Sum.inr j) =
        if (if i = 0 then 0 else Fin.last m) = j then ε else 0 := by
      have hne : (Sum.inl i : CycleIndex m) ≠ Sum.inr j := by simp
      by_cases h : (if i = 0 then 0 else Fin.last m) = j <;>
        simp [M, Signing.offAbs, hne, cycleWitness, cycleCoupling, pathCoupling, h, abs_of_pos hε]
    simp [hEntry, Finset.sum_ite_eq]
  change (∑ j : CycleIndex m, Signing.offAbs M (Sum.inl i) j) < _
  rw [Fintype.sum_sum_type, hEnd, Fin.sum_univ_two]
  have habs : |M (Sum.inl 0) (Sum.inl 1)| < ε := by
    rw [abs_of_pos (show 0 < M (Sum.inl 0) (Sum.inl 1) from hPos)]
    exact hLt
  fin_cases i
  · have h0 : Signing.offAbs M (Sum.inl 0) (Sum.inl 0) = 0 := by simp [Signing.offAbs]
    have h1 : Signing.offAbs M (Sum.inl 0) (Sum.inl 1) = |M (Sum.inl 0) (Sum.inl 1)| := by
      simp [Signing.offAbs]
    change Signing.offAbs M (Sum.inl 0) (Sum.inl 0) + Signing.offAbs M (Sum.inl 0) (Sum.inl 1) + ε < _
    rw [h0, h1]
    linarith
  · have h0 : Signing.offAbs M (Sum.inl 1) (Sum.inl 0) = |M (Sum.inl 0) (Sum.inl 1)| := by
      simpa [Signing.offAbs] using congrArg abs hEq
    have h1 : Signing.offAbs M (Sum.inl 1) (Sum.inl 1) = 0 := by simp [Signing.offAbs]
    change Signing.offAbs M (Sum.inl 1) (Sum.inl 0) + Signing.offAbs M (Sum.inl 1) (Sum.inl 1) + ε < _
    rw [h0, h1]
    linarith

/-- Every positive parameter through `1/8` realizes an obstruction in every
cycle length. The row ratio maximum `2 * ε` is attained at each interior vertex. -/
theorem cycleWitness_uniform (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 8) :
    (cycleWitness m ε).PosDef ∧
      fourPoint (cycleWitness m ε) (cycleBase m) (Sum.inl 0) (Sum.inl 1) < 0 ∧
      (∀ i j : CycleIndex m, i ≠ j →
        (cycleWitness m ε i j ≠ 0 ↔ canonicalCycleEdge i j) ∧
          (0 < cycleWitness m ε i j ↔ canonicalCyclePositive i j)) ∧
      (∀ i : CycleIndex m, ∑ j, Signing.offAbs (cycleWitness m ε) i j ≤ 2 * ε * cycleWitness m ε i i) ∧
      (∀ i : Fin (m + 1), ∑ j : CycleIndex m, Signing.offAbs (cycleWitness m ε) (Sum.inr i) j =
        2 * ε * cycleWitness m ε (Sum.inr i) (Sum.inr i)) := by
  have hD := cycleInterior_posDef_of_two_mul_lt_one m hε.le (by linarith)
  obtain ⟨hPD, hDef⟩ := cycleWitness_posDef_and_defect_of_interior m hε hD
  have hInt (i : Fin (m + 1)) : ∑ j : CycleIndex m, Signing.offAbs (cycleWitness m ε) (Sum.inr i) j =
      2 * ε * cycleWitness m ε (Sum.inr i) (Sum.inr i) := by
    rw [cycleWitness_interiorRow hε.le]
    simp [cycleWitness, cycleInterior]
  refine ⟨hPD, hDef, cycleWitness_offdiag_pattern_of_interior m hε hD, ?_, hInt⟩
  rintro (i | i)
  · calc
      (∑ j, Signing.offAbs (cycleWitness m ε) (Sum.inl i) j) ≤ 2 * ε := (cycleWitness_endpointRow hε hs i).le
      _ ≤ 2 * ε * cycleWitness m ε (Sum.inl i) (Sum.inl i) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (cycleWitness_diag_ge_one_of_interior m hD (Sum.inl i)) (show 0 ≤ 2 * ε by positivity)
  · exact (hInt i).le

/-- The canonical witness attains its normalized dominance exactly. -/
theorem rowDominance_cycleWitness (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 8) :
    rowDominance (cycleWitness m ε) = 2 * ε := by
  let M := cycleWitness m ε
  obtain ⟨hPD, _, _, hUpper, hAttains⟩ := cycleWitness_uniform m hε hs
  change rowDominance M = 2 * ε
  apply le_antisymm
  · exact (rowDominance_le_iff M hPD (2 * ε) (by positivity)).mpr hUpper
  · have h := (rowDominance_le_iff M hPD _ (rowDominance_nonneg M)).mp le_rfl (Sum.inr 0)
    rw [hAttains 0] at h
    exact le_of_mul_le_mul_right h hPD.diag_pos

/-- Exact four-point defect and its strict negativity throughout the uniform
parameter interval. -/
theorem cycleWitness_exact_defect (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 8) :
    let w := cycleTuning m ε
    let β := cycleGram m ε 0 1
    fourPoint (cycleWitness m ε) (cycleBase m) (Sum.inl 0) (Sum.inl 1) =
      -(w * β) / (1 - w ^ 2) ∧ -(w * β) / (1 - w ^ 2) < 0 :=
  (cycleWitness_posDef_and_exact_defect_of_interior m hε
    (cycleInterior_posDef_of_two_mul_lt_one m hε.le (by linarith))).2

private theorem map_matrix_inv {K L ι : Type*} [Field K] [Field L]
    [Fintype ι] [DecidableEq ι] (f : K →+* L) (M : Matrix ι ι K) :
    (M⁻¹).map f = (M.map f)⁻¹ := by
  have hd : (M.map f).det = f M.det := (f.map_det M).symm
  have ha : (M.map f).adjugate = M.adjugate.map f := (f.map_adjugate M).symm
  ext i j
  simp [Matrix.inv_def, hd, ha, Ring.inverse_eq_inv, smul_eq_mul]

private theorem cast_cycleInterior (m : ℕ) (ε : ℚ) :
    (cycleInterior m ε).map (Rat.castHom ℝ) = cycleInterior m (ε : ℝ) := by
  ext i j
  by_cases he : i = j <;> by_cases hn : pathNext i j <;> simp [cycleInterior, he, hn]

private theorem cast_cycleCoupling (m : ℕ) (ε : ℚ) :
    (cycleCoupling m ε).map (Rat.castHom ℝ) = cycleCoupling m (ε : ℝ) := by
  ext i j
  by_cases he : (if i = 0 then 0 else Fin.last m) = j <;>
    simp [cycleCoupling, pathCoupling, he]

private theorem cast_cycleGram (m : ℕ) (ε : ℚ) :
    (cycleGram m ε).map (Rat.castHom ℝ) = cycleGram m (ε : ℝ) := by
  simp only [cycleGram, Matrix.map_mul, map_matrix_inv, Matrix.transpose_map,
    cast_cycleInterior, cast_cycleCoupling]

private theorem cast_cycleTuning (m : ℕ) (ε : ℚ) :
    ((cycleTuning m ε : ℚ) : ℝ) = cycleTuning m (ε : ℝ) := by
  have hh (i j : Fin 2) : ((cycleGram m ε i j : ℚ) : ℝ) = cycleGram m (ε : ℝ) i j :=
    congrFun (congrFun (cast_cycleGram m ε) i) j
  simp only [cycleTuning, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, hh]

private theorem cast_cycleEndpoints (m : ℕ) (ε : ℚ) :
    (cycleEndpoints m ε).map (Rat.castHom ℝ) = cycleEndpoints m (ε : ℝ) := by
  have hT : (!![1, cycleTuning m ε; cycleTuning m ε, 1] : Matrix (Fin 2) (Fin 2) ℚ).map
      (Rat.castHom ℝ) = !![1, cycleTuning m (ε : ℝ); cycleTuning m (ε : ℝ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cast_cycleTuning]
  simp only [cycleEndpoints, Matrix.map_add _ (map_add (Rat.castHom ℝ)), Matrix.map_mul, map_matrix_inv,
    Matrix.transpose_map, cast_cycleInterior, cast_cycleCoupling, hT]

/-- Entrywise coercion preserves the rational witness formula exactly. -/
theorem ratReal_cycleWitness (m : ℕ) (ε : ℚ) :
    ratReal (cycleWitness m ε) = cycleWitness m (ε : ℝ) := by
  change (cycleWitness m ε).map (Rat.castHom ℝ) = _
  simp only [cycleWitness, Matrix.fromBlocks_map, Matrix.transpose_map, cast_cycleInterior,
    cast_cycleCoupling, cast_cycleEndpoints]

/-- For every cycle length and positive row ratio target, a rational matrix has
the exact canonical cycle pattern, a negative principal inverse-trace defect,
and every off-diagonal absolute row sum below the target times its diagonal. -/
theorem exists_rational_cycle_witness (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ P : Matrix (CycleIndex m) (CycleIndex m) ℚ,
      (ratReal P).PosDef ∧
      (∀ i : CycleIndex m, 1 ≤ P i i) ∧
      (∀ i : CycleIndex m, ∑ j, Signing.offAbs (ratReal P) i j < η * ratReal P i i) ∧
      (∀ i j : CycleIndex m, i ≠ j →
        (P i j ≠ 0 ↔ canonicalCycleEdge i j) ∧ (0 < P i j ↔ canonicalCyclePositive i j)) ∧
      fourPoint (ratReal P) (cycleBase m) (Sum.inl 0) (Sum.inl 1) < 0 := by
  have hMin : 0 < min (1 / 8 : ℝ) (η / 2) := lt_min (by norm_num) (by positivity)
  obtain ⟨ε, hε, hεbound⟩ := exists_rat_btwn hMin
  have hε' : (0 : ℝ) < (ε : ℝ) := hε
  obtain ⟨hsmall, htarget⟩ := lt_min_iff.mp hεbound
  obtain ⟨hPD, hDef, hPattern, hRows, _⟩ := cycleWitness_uniform m hε' hsmall.le
  have hD := cycleInterior_posDef_of_two_mul_lt_one m hε'.le (by linarith)
  refine ⟨cycleWitness m ε, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ratReal_cycleWitness]
    exact hPD
  · intro i
    have he : ((cycleWitness m ε i i : ℚ) : ℝ) = cycleWitness m (ε : ℝ) i i :=
      congrFun (congrFun (ratReal_cycleWitness m ε) i) i
    have hdg : (1 : ℝ) ≤ ((cycleWitness m ε i i : ℚ) : ℝ) := by
      rw [he]
      exact cycleWitness_diag_ge_one_of_interior m hD i
    exact_mod_cast hdg
  · rw [ratReal_cycleWitness]
    intro i
    exact (hRows i).trans_lt (mul_lt_mul_of_pos_right (by linarith) hPD.diag_pos)
  · intro i j hij
    have he : ((cycleWitness m ε i j : ℚ) : ℝ) = cycleWitness m (ε : ℝ) i j :=
      congrFun (congrFun (ratReal_cycleWitness m ε) i) j
    rw [← Rat.cast_ne_zero (α := ℝ), ← Rat.cast_pos (K := ℝ), he]
    exact hPattern i j hij
  · rw [ratReal_cycleWitness]
    exact hDef

end InverseTrace

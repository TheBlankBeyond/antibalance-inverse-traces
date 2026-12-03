import InverseTrace.GraphMatrix
import InverseTrace.CycleIndex

open scoped BigOperators

namespace InverseTrace

open Signing

variable {V : Type*}

private def ratSignature (s : V → Bool) (i : V) : ℚ :=
  if s i = true then -1 else 1

private theorem ratReal_switch (s : V → Bool) (P : Matrix V V ℚ) :
    ratReal (switch (ratSignature s) P) = switch (realSignature s) (ratReal P) := by
  ext i j
  cases h₁ : s i <;> cases h₂ : s j <;>
    simp [ratReal, switch, ratSignature, realSignature, h₁, h₂]

private theorem switched_eq_zero (s : V → Bool) (Q : Matrix V V ℚ) (a b : V) :
    switch (ratSignature s) Q a b = 0 ↔ Q a b = 0 := by
  cases h₁ : s a <;> cases h₂ : s b <;> simp [switch, ratSignature, h₁, h₂]

private theorem switched_positive_of_positive (s : V → Bool) (Q : Matrix V V ℚ)
    (a b : V) (h : 0 < Q a b) :
    0 < switch (ratSignature s) Q a b ↔ Bool.xor (s a) (s b) = false := by
  cases h₁ : s a <;> cases h₂ : s b <;>
    simp [switch, ratSignature, h₁, h₂, h, not_lt.mpr h.le]

private theorem switched_positive_of_negative (s : V → Bool) (Q : Matrix V V ℚ)
    (a b : V) (h : Q a b < 0) :
    0 < switch (ratSignature s) Q a b ↔ Bool.xor (s a) (s b) = true := by
  cases h₁ : s a <;> cases h₂ : s b <;>
    simp [switch, ratSignature, h₁, h₂, h, not_lt.mpr h.le]

/-- A witness on the canonical signed cycle transfers, with its defect unchanged,
to any induced bad cycle and completes to the full signed support. -/
theorem transfer_rational_cycle_witness [Fintype V] (S : Signing V) {m : ℕ}
    (f : Fin 2 ⊕ Fin (m + 1) → V) (hf : Function.Injective f) (s : V → Bool)
    (hEdges : ∀ i j, S.edge (f i) (f j) ↔ cycleClosingEdge i j ∨ cyclePathEdge i j)
    (hClosing : ∀ i j, cycleClosingEdge i j →
      S.positive (f i) (f j) ≠ Bool.xor (s (f i)) (s (f j)))
    (hPath : ∀ i j, cyclePathEdge i j →
      S.positive (f i) (f j) = Bool.xor (s (f i)) (s (f j)))
    (Q : Matrix (Fin 2 ⊕ Fin (m + 1)) (Fin 2 ⊕ Fin (m + 1)) ℚ)
    (hQEdge : ∀ i j, i ≠ j → (Q i j ≠ 0 ↔ cycleClosingEdge i j ∨ cyclePathEdge i j))
    (hQClose : ∀ i j, cycleClosingEdge i j → 0 < Q i j)
    (hQPath : ∀ i j, cyclePathEdge i j → Q i j < 0)
    (hSymm : ∀ i j, Q i j = Q j i) (hDiag : ∀ i, 1 ≤ Q i i)
    (scale η : ℝ) (hscale : 0 ≤ scale) (hMargin : scale < min 1 η)
    (hRows : ∀ i, ∑ j, offAbs (ratReal Q) i j ≤ scale * ratReal Q i i)
    (hDefect : fourPoint (ratReal Q) (Set.range (@Sum.inr (Fin 2) (Fin (m + 1))))
      (.inl 0) (.inl 1) < 0) :
    ∃ M : Matrix V V ℚ, S.Realizes M ∧ (ratReal M).PosDef ∧
      (∀ i, ∑ j, offAbs (ratReal M) i j < min 1 η * ratReal M i i) ∧
      fourPoint (ratReal M) (Set.range (fun i : Fin (m + 1) => f (.inr i)))
        (f (.inl 0)) (f (.inl 1)) < 0 := by
  classical
  let W := Fin 2 ⊕ Fin (m + 1)
  let U := Set.range f
  let e : W ≃ U := Equiv.ofInjective f hf
  letI := Fintype.ofFinite U
  let Q' := switch (ratSignature (s ∘ f)) Q
  let P : Matrix U U ℚ := Q'.submatrix e.symm e.symm
  have he (i : W) : (e i).val = f i := rfl
  have hP (a b : W) : P (e a) (e b) = Q' a b := by simp [P]
  have hPdiag (a : W) : P (e a) (e a) = Q a a := by
    rw [hP]
    cases hs : s (f a) <;> simp [Q', switch, ratSignature, hs]
  have hR : (S.on U).Realizes P := by
    intro a b hab
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    have hij : i ≠ j := fun h => hab (congrArg e h)
    change (P (e i) (e j) ≠ 0 ↔ S.edge (f i) (f j)) ∧
      (S.edge (f i) (f j) → (0 < P (e i) (e j) ↔ S.positive (f i) (f j) = true))
    rw [hP, hEdges]
    constructor
    · exact (not_congr (switched_eq_zero (s ∘ f) Q i j)).trans (hQEdge i j hij)
    · rintro (hc | hp)
      · rw [switched_positive_of_positive (s ∘ f) Q i j (hQClose i j hc)]
        have hs := hClosing i j hc
        change Bool.xor (s (f i)) (s (f j)) = false ↔ S.positive (f i) (f j) = true
        cases h₁ : Bool.xor (s (f i)) (s (f j)) <;>
          cases h₂ : S.positive (f i) (f j) <;> simp_all
      · rw [switched_positive_of_negative (s ∘ f) Q i j (hQPath i j hp)]
        simp only [Function.comp_apply, hPath i j hp]
  have hPS : ∀ a b, P a b = P b a := by
    intro a b
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    rw [hP, hP]
    unfold Q' switch
    rw [hSymm i j]
    ring
  have hPD (a : U) : 1 ≤ P a a := by
    obtain ⟨i, rfl⟩ := e.surjective a
    rw [hPdiag]
    exact hDiag i
  have hOff (i j : W) : offAbs (ratReal P) (e i) (e j) = offAbs (ratReal Q) i j := by
    by_cases hij : i = j
    · subst j
      simp [offAbs]
    · have heij : e i ≠ e j := fun hh => hij (e.injective hh)
      simp only [offAbs, hij, heij, if_false, ratReal, hP]
      cases h₁ : s (f i) <;> cases h₂ : s (f j) <;>
        simp [Q', switch, ratSignature, h₁, h₂]
  have hPR (a : U) : ∑ b, offAbs (ratReal P) a b ≤ scale * ratReal P a a := by
    obtain ⟨i, rfl⟩ := e.surjective a
    rw [← e.sum_comp (fun j => offAbs (ratReal P) (e i) j)]
    simp only [hOff, ratReal, hPdiag]
    exact hRows i
  let B : Set W := Set.range (@Sum.inr (Fin 2) (Fin (m + 1)))
  have hReindex : (ratReal P).submatrix e e = ratReal Q' := by
    ext i j
    exact congrArg (fun x : ℚ => (x : ℝ)) (hP i j)
  have hD : fourPoint (ratReal P) (e '' B) (e (.inl 0)) (e (.inl 1)) < 0 := by
    have heq : fourPoint ((ratReal P).submatrix e e) B (.inl 0) (.inl 1) =
        fourPoint (ratReal P) (e '' B) (e (.inl 0)) (e (.inl 1)) :=
      fourPoint_submatrix_image (ratReal P) e.toEmbedding B (.inl 0) (.inl 1)
    rw [← heq, hReindex, ratReal_switch,
      fourPoint_switch (realSignature (s ∘ f)) (fun i => by
        cases hs : s (f i) <;> norm_num [realSignature, hs])]
    exact hDefect
  obtain ⟨M, hM, hMD, hmrows, _, hMneg⟩ := rational_exterior_witness S U P hR hPS
    hPD scale η hscale hMargin hPR (e '' B) (e (.inl 0)) (e (.inl 1)) hD
  refine ⟨M, hM, hMD, hmrows, ?_⟩
  have hb : Subtype.val '' (e '' B) = Set.range (fun i : Fin (m + 1) => f (.inr i)) := by
    rw [Set.image_image]
    change f '' B = _
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hx⟩
      exact ⟨j, hx⟩
    · rintro ⟨j, hx⟩
      exact ⟨.inr j, ⟨j, rfl⟩, hx⟩
  simpa only [hb, he] using hMneg

end InverseTrace

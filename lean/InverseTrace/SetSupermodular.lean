import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace InverseTrace

variable {V : Type*} [Finite V]

/-- Global union/intersection supermodularity is equivalent to the distinct-element
four-point inequalities on a finite ground set. -/
theorem supermodular_iff_fourPoint (f : Set V → ℝ) :
    (∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B)) ↔
      (∀ (A : Set V) (i j : V), i ≠ j → i ∉ A → j ∉ A →
        0 ≤ f (insert i (insert j A)) - f (insert i A) - f (insert j A) + f A) := by
  classical
  constructor
  · intro h A i j hij hi hj
    have hU : insert i A ∪ insert j A = insert i (insert j A) := by
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff]
      tauto
    have hI : insert i A ∩ insert j A = A := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | hx, rfl | hx⟩
        · exact (hij rfl).elim
        · exact hx
        · exact hx
        · exact hx
      · intro hx
        exact ⟨.inr hx, .inr hx⟩
    have h₀ := h (insert i A) (insert j A)
    rw [hU, hI] at h₀
    linarith only [h₀]
  · intro h
    have step_mono (A : Set V) (i : V) (C : Set V) (hi : i ∉ A ∪ C) :
        f (insert i A) - f A ≤ f (insert i (A ∪ C)) - f (A ∪ C) := by
      induction C, Set.toFinite C using Set.Finite.induction_on with
      | empty => simp
      | @insert j C _ _ ih =>
        rw [Set.union_insert] at hi ⊢
        obtain ⟨hij, hi'⟩ := not_or.mp (mt Set.mem_insert_iff.mpr hi)
        refine (ih hi').trans ?_
        by_cases hj : j ∈ A ∪ C
        · simp [Set.insert_eq_of_mem hj]
        · have hh := h (A ∪ C) i j hij hi' hj
          linarith only [hh]
    have gains (A B C : Set V) (hAB : A ⊆ B) (hCB : Disjoint C B) :
        f (A ∪ C) - f A ≤ f (B ∪ C) - f B := by
      induction C, Set.toFinite C using Set.Finite.induction_on with
      | empty => simp
      | @insert j C hC _ ih =>
        have hnB : j ∉ B := fun hj => Set.disjoint_left.mp hCB (Set.mem_insert j C) hj
        have hn : j ∉ B ∪ C := not_or.mpr ⟨hnB, hC⟩
        have hCB' : Disjoint C B :=
          Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hCB (Set.mem_insert_of_mem _ hx) hy
        have hsub : (A ∪ C) ∪ B = B ∪ C := by
          ext x
          simp only [Set.mem_union]
          exact ⟨fun hx => hx.elim (fun hx => hx.elim (fun h => .inl (hAB h)) .inr) .inl,
            fun hx => hx.elim .inr (fun h => .inl (.inr h))⟩
        have hstep := step_mono (A ∪ C) j B (hsub.symm ▸ hn)
        rw [hsub] at hstep
        have hprev := ih hCB'
        rw [Set.union_insert, Set.union_insert]
        linarith only [hstep, hprev]
    intro A B
    have hAB : A ∩ B ⊆ B := Set.inter_subset_right
    have hDisj : Disjoint (A \ B) B := Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2 h₂
    have h₀ := gains (A ∩ B) B (A \ B) hAB hDisj
    have h₁ : (A ∩ B) ∪ (A \ B) = A := by
      ext x
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        by_cases hx : x ∈ B
        · exact .inl ⟨h, hx⟩
        · exact .inr ⟨h, hx⟩
    have h₂ : B ∪ (A \ B) = A ∪ B := by
      ext x
      constructor
      · rintro (h | h)
        · exact .inr h
        · exact .inl h.1
      · rintro (h | h)
        · by_cases hx : x ∈ B
          · exact .inl hx
          · exact .inr ⟨h, hx⟩
        · exact .inl h
    rw [h₁, h₂] at h₀
    linarith only [h₀]

end InverseTrace

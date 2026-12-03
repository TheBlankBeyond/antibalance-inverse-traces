import InverseTrace.NystromGreedy
import InverseTrace.Characterization

namespace InverseTrace

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private theorem hasBundleRatio_one {f : Finset n → ℝ}
    (hf : ∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y) : HasBundleRatio f 1 := by
  intro L A hdis
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    have hA : Disjoint L A := Finset.disjoint_left.mpr fun x hL hA =>
      Finset.disjoint_left.mp hdis hL (Finset.mem_insert_of_mem hA)
    have hU : insert i L ∪ (L ∪ A) = L ∪ insert i A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hI : insert i L ∩ (L ∪ A) = L := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hy⟩
        · exact hy.resolve_right hi
        · exact hx
      · exact fun hx => ⟨Or.inr hx, Or.inl hx⟩
    have h := hf (insert i L) (L ∪ A)
    rw [hU, hI] at h
    have h' := ih hA
    rw [Finset.sum_insert hi]
    simp only [one_mul] at h' ⊢
    linarith only [h, h']

/-- On an antibalanced exact support, the unweakened greedy factor holds for
the complete inverse-trace gain and its affine residual. -/
theorem nystromGreedy_of_antibalanced {P : Matrix n n ℝ} (hP : P.PosDef)
    (support : Signing n) (hSupport : support.Realizes P) (hA : support.Antibalanced)
    {k : ℕ} (hk : 0 < k) {S : ℕ → Finset n} (hS : GreedySequence (nystromGain P) k S)
    (O : Finset n) (hO : O.card ≤ k) :
    greedyFactor k 1 * nystromGain P O ≤ nystromGain P (S k) ∧
      nystromError P (S k) ≤ (1 - greedyFactor k 1) * nystromError P ∅ +
        greedyFactor k 1 * nystromError P O := by
  have hSuper := (universalSetPairs_iff_antibalanced support).mpr hA P hP hSupport
  have hSub (X Y : Finset n) :
      nystromGain P (X ∪ Y) + nystromGain P (X ∩ Y) ≤ nystromGain P X + nystromGain P Y := by
    have h := hSuper ((X : Set n)ᶜ) ((Y : Set n)ᶜ)
    rw [← Set.compl_inter, ← Set.compl_union] at h
    have h' : nystromError P X + nystromError P Y ≤
        nystromError P (X ∩ Y) + nystromError P (X ∪ Y) := by
      simpa [nystromError] using h
    unfold nystromGain
    linarith only [h']
  have hg := greedy_gain_bound (nystromGain P) (nystromGain_monotone hP)
    (sub_self _) (by norm_num : (0 : ℝ) ≤ 1) le_rfl (hasBundleRatio_one hSub) hk hS O hO
  exact ⟨hg, affine_residual_of_gain (nystromError P) _ hg⟩

end InverseTrace

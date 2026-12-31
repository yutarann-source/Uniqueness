module

public import MaximalRelevantVariables.Canonical

public section

namespace MaximalRelevantVariables.Uniqueness

open Finset
variable {n d : ℕ}

/-- The saturation step shared by the root and nonroot cases of Lemma 4D. -/
theorem saturated (f : BooleanFunction n) (hf : DegLE (toReal f) d)
    (Y : Finset (Fin n)) (hy : Y.card = R d) (hs : Y ⊆ relSet f) :
    Y = relSet f :=
  eq_of_subset_of_card_le hs (by rw [hy]; exact card_relSet_le_R f hf)

/-- In the root case, multiplication by the surviving sign preserves all
relevant variables distinct from b. Saturation then forces the two opposite
slices of f₋ to be negatives. -/
theorem opposite_slices (g : BooleanFunction n) (b : Fin n) (Y : Finset (Fin n))
    (hb : b ∉ Y) (hy : Y.card = R d) (hs : Y ⊆ relSet g)
    (hd : DegLE (toReal (fun x => x b * g x)) d) (x : Cube n) :
    g (flip b x) = -g x := by
  let V : BooleanFunction n := fun y => y b * g y
  have he : Y = relSet V := by
    refine saturated V hd Y hy ?_
    intro i hi
    have hbi : b ≠ i := by rintro rfl; contradiction
    obtain ⟨y, h⟩ := mem_relSet.mp (hs hi)
    apply mem_relSet.mpr
    refine ⟨y, ?_⟩
    simp only [V, Function.update_of_ne hbi]
    exact fun hEq => h (mul_left_cancel hEq)
  have heq : V (flip b x) = V x := by
    by_contra h
    apply hb
    rw [he, mem_relSet]
    exact ⟨x, h⟩
  change flip b x b * g (flip b x) = x b * g x at heq
  rw [show flip b x b = -x b by simp [flip], neg_mul, neg_eq_iff_eq_neg,
    ← mul_neg] at heq
  exact mul_left_cancel heq

/-- The nonroot replacement has exactly the prescribed inputs.
The equality for R is the numerical theorem of the original project. -/
theorem classify_saturated (f : BooleanFunction n) (hf : DegLE (toReal f) d)
    (Y : Finset (Fin n)) (hy : Y.card = R d) (hs : Y ⊆ relSet f)
    (hr : R d = 3 * 2 ^ (d - 1) - 2) (ih : UniqueAt d) :
    Y = relSet f ∧ Canonical f d := by
  have he := saturated f hf Y hy hs
  refine ⟨he, ih f ((degree_le_iff f d).mpr hf) ?_⟩
  rw [relevantSet_eq_relSet, ← he, hy, hr]

end MaximalRelevantVariables.Uniqueness

module

public import MaximalRelevantVariables.Extremizers
public import MaximalRelevantVariables.Restricted
public import MaximalRelevantVariables.Replacement
public import MaximalRelevantVariables.Root
public import MaximalRelevantVariables.Homogeneous
public import MaximalRelevantVariables.TwoCase

public section

namespace MaximalRelevantVariables.Uniqueness

/-- The construction direction, including irrelevant coordinates and arbitrary signs. -/
theorem canonical_extremal {n d : ℕ} (f : BooleanFunction n) (hd : 1 ≤ d)
    (hf : Canonical f d) :
    degree f = d ∧ (relevantSet f).card = 3 * 2 ^ (d - 1) - 2 :=
  ⟨hf.exact_degree hd, hf.count⟩

/-- Nonhomogeneity test used in Lemma 8. -/
theorem noncanonical_of_lower_term {n d : ℕ} (f : BooleanFunction n)
    (T : Finset (Fin n)) (ht : T.card < d) (hc : walshCoeff f T ≠ 0) :
    ¬ Canonical f d := by
  intro hf
  rw [walshCoeff_eq_fourier] at hc
  exact hc (hf.pure (by omega) T ht.ne)

/-- Section 5 with an explicit witness at the first failing degree. -/
theorem minimal_counterexample (h : ¬ UniquenessTheorem) :
    ∃ d : ℕ, 2 ≤ d ∧ (∀ e : ℕ, 1 ≤ e → e < d → UniqueAt e) ∧
      ∃ (n : ℕ) (f : BooleanFunction n), degree f ≤ d ∧
        (relevantSet f).card = 3 * 2 ^ (d - 1) - 2 ∧ ¬ Canonical f d := by
  obtain ⟨d, hd, hn, ih⟩ := first_failure h
  refine ⟨d, hd, ih, ?_⟩
  unfold UniqueAt at hn
  push Not at hn
  exact hn

end MaximalRelevantVariables.Uniqueness

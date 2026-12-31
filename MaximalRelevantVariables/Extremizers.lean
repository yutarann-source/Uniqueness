module

public import MaximalRelevantVariables.Canonical

public section

namespace MaximalRelevantVariables.Uniqueness

open Finset

/-- Agreement on the relevant coordinates suffices, by the Fourier expansion. -/
theorem agree {n : ℕ} (f : BooleanFunction n) {x y : Cube n}
    (h : ∀ i ∈ relSet f, x i = y i) : f x = f y := by
  apply sgn_injective
  change toReal f x = toReal f y
  rw [fourier_expansion (toReal f) x, fourier_expansion (toReal f) y]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : fourier (toReal f) S = 0
  · rw [hs, zero_mul, zero_mul]
  · exact congrArg (fourier (toReal f) S * ·)
      (prod_congr rfl fun i hi => congrArg sgn (h i (mem_relSet_of_fourier hs hi)))

/-- The base case of (3). A function with one relevant input is a signed dictator. -/
theorem unique_one : UniqueAt 1 := by
  intro n f _ hc
  rw [relevantSet_eq_relSet] at hc
  norm_num at hc
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  obtain ⟨x, hx⟩ := mem_relSet.mp (show i ∈ relSet f by simp [hi])
  change ∃ (e : Unit ↪ Fin n) (σ : Unit → ℤˣ), ∀ y, f y = σ () * y (e ())
  refine ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => f x * x i, ?_⟩
  intro y
  change f y = f x * x i * y i
  have hs : x i * x i = 1 := by rcases Int.units_eq_one_or (x i) with h | h <;> simp [h]
  rw [mul_assoc]
  by_cases hy : y i = x i
  · rw [hy, hs, mul_one]
    apply agree
    simpa [hi] using hy
  · have hn := Int.units_ne_iff_eq_neg.mp hy
    rw [hn, mul_neg, hs, mul_neg, mul_one, ← Int.units_ne_iff_eq_neg.mp hx]
    apply agree
    simpa [hi] using hn

/-- The set of candidate counterexamples is nonempty at a least positive degree
if the proposed theorem fails. -/
theorem first_failure (h : ¬ UniquenessTheorem) :
    ∃ d : ℕ, 2 ≤ d ∧ ¬ UniqueAt d ∧ ∀ e : ℕ, 1 ≤ e → e < d → UniqueAt e := by
  classical
  unfold UniquenessTheorem at h
  push Not at h
  obtain ⟨hd, hf⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ?_, hf, ?_⟩
  · by_contra! hlt
    exact hf (by rw [show Nat.find h = 1 by omega]; exact unique_one)
  · intro e he hlt
    by_contra hn
    exact Nat.find_min h hlt ⟨he, hn⟩

end MaximalRelevantVariables.Uniqueness

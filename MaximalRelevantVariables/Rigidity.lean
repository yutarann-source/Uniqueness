module

public import MaximalRelevantVariables.Boolean

@[expose] public section

namespace MaximalRelevantVariables.Uniqueness

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def PureLevel (H : (ι → ℤˣ) → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≠ d → fourier H S = 0

/-- Orthogonality in (22) by Parseval. -/
theorem orthogonal {d l : ℕ} (hlt : l < d) {H D : (ι → ℤˣ) → ℝ}
    (hH : PureLevel H d) (hD : DegLE D l) : ∑ x, H x * D x = 0 := by
  rw [sum_mul_eq]
  suffices ∑ S, fourier H S * fourier D S = 0 by rw [this, mul_zero]
  apply sum_eq_zero
  intro S _
  by_cases hs : S.card = d
  · rw [hD S (by omega), mul_zero]
  · rw [hH S hs, zero_mul]

/-- Equations (22)–(24). The two slices are the values of f₋ at b = ±1. -/
theorem recover_outside {d : ℕ} (hd : 2 ≤ d) (H : (ι → ℤˣ) → ℝ)
    (u v : (ι → ℤˣ) → ℤˣ) (hp : PureLevel H d)
    (ht : ∀ x, H x = 0 ∨ H x = 1 ∨ H x = -1)
    (hdeg : DegLE (fun x => H x - (sgn (u x) + sgn (v x)) / 2) (d - 2))
    (x : ι → ℤˣ) (hx : H x ≠ 0) : sgn (u x) = H x ∧ sgn (v x) = H x := by
  have he := orthogonal (by omega : d - 2 < d) hp hdeg
  have hn : ∀ y : ι → ℤˣ, y ∈ univ →
      0 ≤ H y * (H y - (sgn (u y) + sgn (v y)) / 2) := by
    intro y _
    rcases ht y with h | h | h <;>
      rcases sgn_eq_one_or (u y) with a | a <;>
      rcases sgn_eq_one_or (v y) with b | b <;> norm_num [h, a, b]
  have hz := (sum_eq_zero_iff_of_nonneg hn).mp he x (mem_univ x)
  rcases (ht x).resolve_left hx with h | h <;>
    rcases sgn_eq_one_or (u x) with a | a <;>
    rcases sgn_eq_one_or (v x) with b | b <;> norm_num [h, a, b] at hz
  all_goals norm_num [h, a, b]

/-- Lemma 4B in the decomposition P = A + aB + bC + abD.
The conclusion is an identity for arbitrary real a,b. -/
theorem diagonal_factor {d : ℕ} (A B C D : (ι → ℤˣ) → ℝ)
    (ε : ℝ) (hε : ε ^ 2 = 1) (ha : PureLevel A (d + 2)) (hd : DegLE D d)
    (hz : ∀ x, ∀ b : ℝ, b ^ 2 = 1 →
      A x + ε * b * B x + b * C x + ε * b * b * D x = 0)
    (x : ι → ℤˣ) (a b : ℝ) :
    A x + a * B x + b * C x + a * b * D x = (a - ε * b) * B x := by
  have hAD : A = fun y => -ε * D y := by
    funext y
    linarith [hz y 1 (by norm_num), hz y (-1) (by norm_num)]
  have hzero : A x = 0 := by
    apply eq_zero_of_fourier_eq_zero
    intro S
    by_cases h : S.card = d + 2
    · rw [hAD, fourier_const_mul, hd S (by omega), mul_zero]
    · exact ha S h
  have hx := congrFun hAD x
  change A x = -ε * D x at hx
  have he : ε ≠ 0 := by intro h; norm_num [h] at hε
  have hD : D x = 0 := (mul_eq_zero.mp (hx.symm.trans hzero)).resolve_left (neg_ne_zero.mpr he)
  have hc : C x = -ε * B x := by linarith [hz x 1 (by norm_num), hz x (-1) (by norm_num)]
  rw [hc, hzero, hD]
  ring

/-- Equation (18), allowing a bottom pair of leaves to act as selectors. -/
theorem exchange (s t a b : ℝ) :
    (s + t) / 2 * a + (s - t) / 2 * b = (a + b) / 2 * s + (a - b) / 2 * t := by
  ring

end MaximalRelevantVariables.Uniqueness

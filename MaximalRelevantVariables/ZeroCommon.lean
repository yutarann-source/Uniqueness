module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

public section

namespace MaximalRelevantVariables.Uniqueness

/-- The strict exponential estimate following (61). -/
theorem growth (k : ℕ) (hk : 5 ≤ k) :
    (10 * (k : ℝ) - 11) * (k + 1) < 9 * (2 : ℝ) ^ k - 4 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (5 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ 10 * k + 21 by positivity)]

/-- Section 13.1. Incompatibility of (35), (36), (60) when s = k. -/
theorem exclude_zero_common (k : ℕ) (r h : ℝ) (hk : 4 ≤ k)
    (hr : 3 / 2 ≤ r) (hint : ∃ z : ℤ, (2 : ℝ) ^ k * r = z)
    (hd : r * (3 - 2 / (2 : ℝ) ^ k) ≤ k + 1)
    (hh : h ≤ 2 * k * r)
    (h60 : 3 * (2 : ℝ) ^ k + 1 + (12 - 16 / (2 : ℝ) ^ k) * r ≤ 5 * h) :
    False := by
  rcases hk.eq_or_lt with he | hk
  · subst k
    obtain ⟨z, hz⟩ := hint
    norm_num at hz hd hh h60
    have hlo : (27 : ℝ) < z := by linarith
    have hhi : (z : ℝ) < 28 := by linarith
    have hl : 27 < z := by exact_mod_cast hlo
    have hu : z < 28 := by exact_mod_cast hhi
    omega
  have hk5 : 5 ≤ k := hk
  have hg := growth k hk5
  have hp : (32 : ℝ) ≤ 2 ^ k := by
    calc
      (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk5
  have hq : (16 : ℝ) / 2 ^ k ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc : (0 : ℝ) ≤ 10 * k - 11 := by
    have : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    linarith
  have hl : 3 * (2 : ℝ) ^ k + 1 ≤ (10 * k - 11) * r := by
    linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ r by linarith)]
  have ht : (0 : ℝ) < 3 - 2 / 2 ^ k := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  have hb : (3 * (2 : ℝ) ^ k + 1) * (3 - 2 / 2 ^ k) ≤ (10 * k - 11) * (k + 1) := (mul_le_mul_of_nonneg_right hl ht.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd hc)
  have ha : 9 * (2 : ℝ) ^ k - 4 ≤ (3 * 2 ^ k + 1) * (3 - 2 / 2 ^ k) := by
    field_simp
    linarith
  exact (not_lt_of_ge (ha.trans hb)) hg

end MaximalRelevantVariables.Uniqueness

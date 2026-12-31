module

public import MaximalRelevantVariables.Constraints

public section

namespace MaximalRelevantVariables.Uniqueness

/-- Section 16. The finite upper bound r ≤ 4 bounds g by 8 after the
first bootstrap. Integer comparisons then suffice for the exponential term. -/
theorem Constraints.ne_two {k c s h g : ℕ} {r b : ℝ} (H : Constraints k c s h g r b) :
    s ≠ 2 := by
  intro hs
  subst s
  have hc := H.common_pos
  have hk := H.lowerK
  have hkc := H.splitDegree
  have hr := H.upperR
  have hh := H.support
  have hl := H.columnLower hc
  have hu := H.columnUpper hc
  norm_num at hr hh hl hu
  let w : ℝ := 1 / 2 ^ c
  have hw : 0 ≤ w := by unfold w; positivity
  have hw4 : w ≤ 1 / 4 := by
    have hc2 : 2 ≤ c := by omega
    have hpow : (2 : ℝ) ^ 2 ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hc2
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at hpow; exact hpow)
  have col : 5 * (1 - w) * (g - 1 : ℝ) + (16 - 4 * r) * w ≤ 3 + 8 * r := by
    unfold w
    simp only [div_eq_mul_inv] at hl hu ⊢
    linarith
  have sq : ((k : ℝ) + 3) ^ 2 < (2 : ℝ) ^ g := by
    have ht := pow_lt_pow_left₀ H.hitting (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at ht
    norm_num at ht
    exact ht
  have hg6 : 6 ≤ g := by
    by_contra! hlt
    have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show g ≤ 5 by omega)
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have h6 : (6 : ℝ) ≤ g := by exact_mod_cast hg6
  have hr2 : 2 < r := by
    by_contra! hle
    nlinarith [mul_nonneg (show 0 ≤ 1 - w by linarith) (show (0 : ℝ) ≤ g - 6 by linarith),
      mul_nonneg hw (sub_nonneg.mpr hle)]
  have hk6 : 6 ≤ k := by
    by_contra! hlt
    have hk5 : (k : ℝ) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
    have hp : (2 : ℝ) ^ 4 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have ht : 2 / (2 : ℝ) ^ k ≤ 1 / 8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hb : (3 : ℝ) - 2 / 2 ^ k ≥ 23 / 8 := by linarith
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ r by linarith)
    have hgrid := H.grid
    obtain ⟨z, hz⟩ := hgrid
    norm_num at hz
    have hz8 : 8 < z := by exact_mod_cast (show (8 : ℝ) < z by linarith)
    have hz9 : (9 : ℝ) ≤ z := by exact_mod_cast (show 9 ≤ z by omega)
    linarith [H.influence]
  have hg7 : 7 ≤ g := by
    by_contra! hlt
    have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show g ≤ 6 by omega)
    have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk6
    nlinarith
  have h7 : (7 : ℝ) ≤ g := by exact_mod_cast hg7
  have hw16 : w ≤ 1 / 16 := by
    have hp : (2 : ℝ) ^ 4 ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at hp; exact hp)
  have hcol : 5 * (15 / 16) * (g - 1 : ℝ) ≤ 3 + 8 * r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw16) (show (0 : ℝ) ≤ g - 1 by linarith),
      mul_nonneg hw (sub_nonneg.mpr hr)]
  have hr3 : 3 < r := by linarith
  have hg8 : g ≤ 8 := by
    have : (g : ℝ) < 9 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hg8
  have hk13 : (k : ℝ) < 13 := by nlinarith
  have he : (2 : ℝ) ^ (6 : ℝ) ≤ 2 ^ ((3 - 2 / (2 : ℝ) ^ 2) * r - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hb := H.spectral hc
  dsimp at hb
  norm_num at he hb
  have hpow : (2 : ℝ) ^ 6 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk6
  have ht : 16 / (2 : ℝ) ^ k ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ r by linarith)]

end MaximalRelevantVariables.Uniqueness

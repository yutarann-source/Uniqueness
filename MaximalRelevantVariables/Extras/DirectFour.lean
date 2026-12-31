module
public import Solution
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open NumericCore
variable {k c s h g : ℕ} {r b : ℝ}

/- The first two grid improvements follow BadSmall. The proof then compares the two exponentials directly. -/
set_option maxHeartbeats 1500000 in
theorem Constraints.ne_four_direct (H : Constraints k c s h g r b)
    (grid : ∃ z : ℤ, (2:ℝ)^s*r = 2*z) : s ≠ 4 := by
  intro he
  subst s
  have hc := H.common_pos
  have hk := H.splitDegree
  have hk4 := H.lowerK
  have hpos : 0 ≤ r := by linarith [H.lowerR]
  have hl := H.columnLower hc
  have hu := H.columnUpper hc
  have hh := H.support
  have hr := H.upperR
  obtain ⟨z,hz⟩ := grid
  norm_num at hl hu hh hz hr
  let w := 1 / (2:ℝ)^c
  have hw : 0 ≤ w := by unfold w; positivity
  have hw1 : w ≤ 1 := by simpa [w] using inv_bound (Nat.zero_le c)
  have col : 33 + 5*((g:ℝ)-1)*(1-w) + (16 - 1*r)*w ≤ 28*r := by
    unfold w
    simp only [div_eq_mul_inv] at hl hu ⊢
    linarith
  have hw5 := inv_bound (show 1 ≤ c by omega)
  change w ≤ _ at hw5
  have hg5 := H.gmin (G := 6) (show 5 ≤ k by omega) (by norm_num)
  norm_num at hg5
  have hg5 : (7:ℝ) ≤ g := by exact_mod_cast hg5
  have hr5 : 16/8 ≤ r := by
    have low : 33 + 5*6*(1-w) + (16 - 1*r)*w ≤ 28*r := by
      linarith [mul_le_mul_of_nonneg_right hg5 (sub_nonneg.mpr hw1)]
    have hi : (15:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 15/8 := by linarith
      norm_num at hw5
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 15 hi
    norm_num at hz'
    linarith
  have spec := H.exp_lower (by omega)
  norm_num at spec
  have shift5 : (53:ℝ) * (1 + 2 * (23/8*r-23/4)/3) ≤ (2:ℝ)^(23/8*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 4) (by decide) (by norm_num)
    norm_num
  have hk7 : 7 ≤ k := by
    have ht : (6:ℝ) < k := by linarith
    have ht' : _ := ht
    norm_cast at ht'
  have hw7 := inv_bound (show 3 ≤ c by omega)
  change w ≤ _ at hw7
  have hg7 := H.gmin (G := 6) (show 7 ≤ k by omega) (by norm_num)
  norm_num at hg7
  have hg7 : (7:ℝ) ≤ g := by exact_mod_cast hg7
  have hr7 : 18/8 ≤ r := by
    have low : 33 + 5*6*(1-w) + (16 - 1*r)*w ≤ 28*r := by
      linarith [mul_le_mul_of_nonneg_right hg7 (sub_nonneg.mpr hw1)]
    have hi : (17:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 17/8 := by linarith
      norm_num at hw7
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 17 hi
    norm_num at hz'
    linarith
  have shift7 : (84:ℝ) * (1 + 2 * (23/8*r-32/5)/3) ≤ (2:ℝ)^(23/8*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 5) (by decide) (by norm_num)
    norm_num
  have hk12 : 12 ≤ k := by
    have ht : (11:ℝ) < k := by linarith
    exact_mod_cast ht
  have hw8 := inv_bound (show 8 ≤ c by omega)
  change w ≤ _ at hw8
  norm_num at hw8
  have hG : (g:ℝ) < (28*r-26)/5 := by
    by_contra! hG
    have hm := mul_le_mul_of_nonneg_right hG (sub_nonneg.mpr hw1)
    linarith [mul_le_mul_of_nonneg_right hr hw]
  have hhit := H.hitting
  have hh1 : 8*((k:ℝ)+3) < (2:ℝ)^(1/4:ℝ) * (2:ℝ)^(23/8*r) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    calc
      _ < (2:ℝ)^(3:ℝ) * (2:ℝ)^((g:ℝ)/2) := by norm_num; linarith
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hq : (2:ℝ)^(1/4:ℝ) < 6/5 := by
    by_contra! hq
    have ht := pow_le_pow_left₀ (by norm_num) hq 4
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at ht
    norm_num at ht
  have hu' := mul_lt_mul_of_pos_right hq (by positivity : 0 < (2:ℝ)^(23/8*r))
  linarith

end MaximalRelevantVariables.Uniqueness

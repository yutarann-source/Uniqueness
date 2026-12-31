module
public import MaximalRelevantVariables.NumericCore
public import MaximalRelevantVariables.TwoCase
/-! Sections 17 and 18. We use the even grid proved in BadParameters. -/
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open NumericCore
variable {k c s h g : ℕ} {r b : ℝ}

lemma Constraints.square_hit (H : Constraints k c s h g r b) :
    ((k:ℝ)+3)^2 < 2^g := by
  have ht := pow_lt_pow_left₀ H.hitting (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show (g:ℝ)/2*((2:ℕ):ℝ) = g by push_cast; ring, Real.rpow_natCast] at ht
  exact ht

lemma Constraints.gmin (H : Constraints k c s h g r b) {K G : ℕ} (hk : K ≤ k)
    (ht : (2:ℝ)^G ≤ ((K:ℝ)+3)^2) : (G:ℝ)+1 ≤ g := by
  have hi : G < g := lt_of_lt_two_pow H.square_hit (ht.trans (by gcongr))
  exact_mod_cast hi

lemma shift_bound {t u x : ℝ} (ht : t ≤ u) (hx : x ≤ (2:ℝ)^t) :
    x * (1 + 2 * (u-t)/3) ≤ (2:ℝ)^u :=
  (mul_le_mul_of_nonneg_right hx (by linarith)).trans (two_rpow_ge_shift ht)

lemma Constraints.exp_lower (H : Constraints k c s h g r b) (hk : 5 ≤ k) :
    let a : ℝ := 3 - 2 / (2:ℝ)^s
    a / 2 * (2:ℝ)^(a*r) + 3 + 8*s - (10*s - 23/2)*r ≤ 8*k := by
  have hu := H.spectral H.common_pos
  dsimp at hu ⊢
  rw [Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at hu
  have hp : (2:ℝ)^5 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  have hq : (16:ℝ)/2^k ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by norm_num at hp; linarith)
  linarith [H.support, mul_le_mul_of_nonneg_right hq (show 0 ≤ r by linarith [H.lowerR])]

lemma inv_bound {n : ℕ} (hn : n ≤ c) :
    1 / (2:ℝ)^c ≤ 1 / (2:ℝ)^n :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)

lemma discrete_lower (z : ℤ) (n : ℕ) (hz : (n:ℝ) < z) : (n:ℝ)+1 ≤ z := by
  have hz' : (n:ℤ) < z := by exact_mod_cast hz
  exact_mod_cast (show (n:ℤ)+1 ≤ z by omega)


set_option maxHeartbeats 1500000 in
theorem Constraints.ne_three (H : Constraints k c s h g r b)
    (grid : ∃ z : ℤ, (2:ℝ)^s*r = 2*z) : s ≠ 3 := by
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
  have col : 9 + 5*((g:ℝ)-1)*(1-w) + (16 - 2*r)*w ≤ 18*r := by
    unfold w
    simp only [div_eq_mul_inv] at hl hu ⊢
    linarith
  have hw4 := inv_bound (show 1 ≤ c by omega)
  change w ≤ _ at hw4
  have hg4 := H.gmin (G := 5) (show 4 ≤ k by omega) (by norm_num)
  norm_num at hg4
  have hg4 : (6:ℝ) ≤ g := by exact_mod_cast hg4
  have hr4 : 7/4 ≤ r := by
    have low : 9 + 5*5*(1-w) + (16 - 2*r)*w ≤ 18*r := by
      linarith [mul_le_mul_of_nonneg_right hg4 (sub_nonneg.mpr hw1)]
    have hi : (6:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 6/4 := by linarith
      norm_num at hw4
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 6 hi
    norm_num at hz'
    linarith
  have hk5 : 5 ≤ k := by
    by_contra! hk'
    have h4 : k = 4 := by omega
    have hd := H.influence
    rw [h4] at hd
    norm_num at hd
    linarith
  have hw5 := inv_bound (show 2 ≤ c by omega)
  change w ≤ _ at hw5
  have hg5 := H.gmin (G := 6) (show 5 ≤ k by omega) (by norm_num)
  norm_num at hg5
  have hg5 : (7:ℝ) ≤ g := by exact_mod_cast hg5
  have hr5 : 8/4 ≤ r := by
    have low : 9 + 5*6*(1-w) + (16 - 2*r)*w ≤ 18*r := by
      linarith [mul_le_mul_of_nonneg_right hg5 (sub_nonneg.mpr hw1)]
    have hi : (7:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 7/4 := by linarith
      norm_num at hw5
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 7 hi
    norm_num at hz'
    linarith
  have spec := H.exp_lower (by omega)
  norm_num at spec
  have shift5 : (45:ℝ) * (1 + 2 * (11/4*r-11/2)/3) ≤ (2:ℝ)^(11/4*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 2) (by decide) (by norm_num)
    norm_num
  have hk7 : 7 ≤ k := by
    have ht : (6:ℝ) < k := by linarith
    have ht' : _ := ht
    norm_cast at ht'
  have hw7 := inv_bound (show 4 ≤ c by omega)
  change w ≤ _ at hw7
  have hg7 := H.gmin (G := 6) (show 7 ≤ k by omega) (by norm_num)
  norm_num at hg7
  have hg7 : (7:ℝ) ≤ g := by exact_mod_cast hg7
  have hr7 : 9/4 ≤ r := by
    have low : 9 + 5*6*(1-w) + (16 - 2*r)*w ≤ 18*r := by
      linarith [mul_le_mul_of_nonneg_right hg7 (sub_nonneg.mpr hw1)]
    have hi : (8:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 8/4 := by linarith
      norm_num at hw7
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 8 hi
    norm_num at hz'
    linarith
  have shift7 : (64:ℝ) * (1 + 2 * (11/4*r-6)/3) ≤ (2:ℝ)^(11/4*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 1) (by decide) (by norm_num)
    norm_num
  have hk9 : 9 ≤ k := by
    have ht : (8:ℝ) < k := by linarith
    have ht' : _ := ht
    norm_cast at ht'
  have hw9 := inv_bound (show 6 ≤ c by omega)
  change w ≤ _ at hw9
  have hg9 := H.gmin (G := 7) (show 9 ≤ k by omega) (by norm_num)
  norm_num at hg9
  have hg9 : (8:ℝ) ≤ g := by exact_mod_cast hg9
  have hr9 : 10/4 ≤ r := by
    have low : 9 + 5*7*(1-w) + (16 - 2*r)*w ≤ 18*r := by
      linarith [mul_le_mul_of_nonneg_right hg9 (sub_nonneg.mpr hw1)]
    have hi : (9:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 9/4 := by linarith
      norm_num at hw9
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 9 hi
    norm_num at hz'
    linarith
  have shift9 : (107:ℝ) * (1 + 2 * (11/4*r-27/4)/3) ≤ (2:ℝ)^(11/4*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 4) (by decide) (by norm_num)
    norm_num
  have hk14 : 14 ≤ k := by
    have ht : (13:ℝ) < k := by linarith
    have ht' : _ := ht
    norm_cast at ht'
  have hw14 := inv_bound (show 11 ≤ c by omega)
  change w ≤ _ at hw14
  have hg14 := H.gmin (G := 8) (show 14 ≤ k by omega) (by norm_num)
  norm_num at hg14
  have hg14 : (9:ℝ) ≤ g := by exact_mod_cast hg14
  have hr14 : 11/4 ≤ r := by
    have low : 9 + 5*8*(1-w) + (16 - 2*r)*w ≤ 18*r := by
      linarith [mul_le_mul_of_nonneg_right hg14 (sub_nonneg.mpr hw1)]
    have hi : (10:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 10/4 := by linarith
      norm_num at hw14
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 10 hi
    norm_num at hz'
    linarith
  have shift14 : (180:ℝ) * (1 + 2 * (11/4*r-15/2)/3) ≤ (2:ℝ)^(11/4*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 2) (by decide) (by norm_num)
    norm_num
  have hk20 : 20 ≤ k := by
    have ht : (19:ℝ) < k := by linarith
    have ht' : _ := ht
    norm_cast at ht'
  have hw20 := inv_bound (show 17 ≤ c by omega)
  change w ≤ _ at hw20
  have hg20 := H.gmin (G := 9) (show 20 ≤ k by omega) (by norm_num)
  norm_num at hg20
  have hg20 : (10:ℝ) ≤ g := by exact_mod_cast hg20
  have hr20 : 12/4 ≤ r := by
    have low : 9 + 5*9*(1-w) + (16 - 2*r)*w ≤ 18*r := by
      linarith [mul_le_mul_of_nonneg_right hg20 (sub_nonneg.mpr hw1)]
    have hi : (11:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 11/4 := by linarith
      norm_num at hw20
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 11 hi
    norm_num at hz'
    linarith
  have shift20 : (256:ℝ) * (1 + 2 * (11/4*r-8)/3) ≤ (2:ℝ)^(11/4*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 1) (by decide) (by norm_num)
    norm_num
  have hw' : w ≤ 1/128 := by norm_num at hw20; linarith
  have gh : (g:ℝ)/2 + 3 ≤ 11/4*r := by
    linarith [mul_nonneg (show 0 ≤ 16-2*r by linarith) hw,
      mul_le_mul_of_nonneg_left hw' (show 0 ≤ (g:ℝ)-1 by linarith)]
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) gh
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)] at he
  norm_num at he
  linarith [H.hitting]

set_option maxHeartbeats 1500000 in
theorem Constraints.ne_four (H : Constraints k c s h g r b)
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
  have shift7 : (64:ℝ) * (1 + 2 * (23/8*r-6)/3) ≤ (2:ℝ)^(23/8*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 1) (by decide) (by norm_num)
    norm_num
  have hk9 : 9 ≤ k := by
    have ht : (8:ℝ) < k := by linarith
    have ht' : _ := ht
    norm_cast at ht'
  have hw9 := inv_bound (show 5 ≤ c by omega)
  change w ≤ _ at hw9
  have hg9 := H.gmin (G := 7) (show 9 ≤ k by omega) (by norm_num)
  norm_num at hg9
  have hg9 : (8:ℝ) ≤ g := by exact_mod_cast hg9
  have hr9 : 20/8 ≤ r := by
    have low : 33 + 5*7*(1-w) + (16 - 1*r)*w ≤ 28*r := by
      linarith [mul_le_mul_of_nonneg_right hg9 (sub_nonneg.mpr hw1)]
    have hi : (19:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 19/8 := by linarith
      norm_num at hw9
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 19 hi
    norm_num at hz'
    linarith
  have shift9 : (128:ℝ) * (1 + 2 * (23/8*r-7)/3) ≤ (2:ℝ)^(23/8*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 1) (by decide) (by norm_num)
    norm_num
  have hk19 : 19 ≤ k := by
    have ht : (18:ℝ) < k := by linarith
    have ht' : _ := ht
    norm_cast at ht'
  have hw19 := inv_bound (show 15 ≤ c by omega)
  change w ≤ _ at hw19
  have hg19 := H.gmin (G := 8) (show 19 ≤ k by omega) (by norm_num)
  norm_num at hg19
  have hg19 : (9:ℝ) ≤ g := by exact_mod_cast hg19
  have hr19 : 21/8 ≤ r := by
    have low : 33 + 5*8*(1-w) + (16 - 1*r)*w ≤ 28*r := by
      linarith [mul_le_mul_of_nonneg_right hg19 (sub_nonneg.mpr hw1)]
    have hi : (20:ℝ) < z := by
      by_contra! h
      have hx : r ≤ 20/8 := by linarith
      norm_num at hw19
      linarith [mul_le_mul_of_nonneg_right hx hw]
    have hz' := discrete_lower z 20 hi
    norm_num at hz'
    linarith
  have shift19 : (180:ℝ) * (1 + 2 * (23/8*r-15/2)/3) ≤ (2:ℝ)^(23/8*r) := by
    apply shift_bound (by linarith)
    apply le_two_rpow_of_pow (n := 2) (by decide) (by norm_num)
    norm_num
  have hw' : w ≤ 1/1024 := by norm_num at hw19; linarith
  have gh : (g:ℝ)/2 + 11/4 ≤ 23/8*r := by
    linarith [mul_nonneg (show 0 ≤ 16-r by linarith) hw,
      mul_le_mul_of_nonneg_left hw' (show 0 ≤ (g:ℝ)-1 by linarith)]
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) gh
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)] at he
  have he' : (32:ℝ)/5 ≤ (2:ℝ)^((11:ℝ)/4) := by
    apply le_two_rpow_of_pow (n := 4) (by decide) (by norm_num)
    norm_num
  linarith [H.hitting, mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (2:ℝ)^((g:ℝ)/2))]

#print axioms Constraints.ne_three
#print axioms Constraints.ne_four
end MaximalRelevantVariables.Uniqueness

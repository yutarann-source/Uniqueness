module
public import Reduction
public import DirectFour
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness

theorem half_grid_exclusion {k c s h g : ℕ} {r b : ℝ} (H : Constraints k c s h g r b)
    (grid : ∃ z : ℤ, (2:ℝ)^s*r = 2*z) : s ≠ 2 := by
  intro hs
  subst s
  have hk := H.lowerK
  have hc := H.splitDegree
  obtain ⟨z,hz⟩ := grid
  have hr := H.upperR
  norm_num at hr hz
  let w := 1/(2:ℝ)^c
  have hw : 0 ≤ w := by unfold w;positivity
  have hw4 : w ≤ 1/4 := by
    have := inv_bound (show 2 ≤ c by omega)
    norm_num at this
    simpa [w] using this
  have col : 5*(1-w)*((g:ℝ)-1)+(16-4*r)*w ≤ 3+8*r := by
    have hh := (column_reduction H).2.1
    norm_num at hh
    unfold w
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  have hg := H.gmin (G := 5) hk (by norm_num)
  norm_num at hg
  have hg : (6:ℝ) ≤ g := by exact_mod_cast hg
  have hr2 : 2 < r := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hw,
      mul_le_mul_of_nonneg_right hg (show 0 ≤ 1-w by linarith)]
  have hr5 : 5/2 ≤ r := by
    have e := discrete_lower z 4 (by norm_num;linarith)
    norm_num at e
    linarith
  have hk7 : 7 ≤ k := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    have ht : 2/(2:ℝ)^k ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by norm_num at hp;linarith)
    have h : (6:ℝ) < k := by linarith [H.influence,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ r)]
    exact_mod_cast h
  have hw32 : w ≤ 1/32 := by
    have := inv_bound (show 5 ≤ c by omega)
    norm_num at this
    simpa [w] using this
  have hg7 := H.gmin (G := 6) hk7 (by norm_num)
  norm_num at hg7
  have hg7 : (7:ℝ) ≤ g := by exact_mod_cast hg7
  have hc' : 5*(31/32)*((g:ℝ)-1) ≤ 3+8*r := by
    linarith [mul_le_mul_of_nonneg_right hr hw,
      mul_le_mul_of_nonneg_right hw32 (show 0 ≤ (g:ℝ)-1 by linarith)]
  have hr417 : 417/128 ≤ r := by linarith
  have hr7 : 7/2 ≤ r := by
    have e := discrete_lower z 6 (by norm_num;linarith)
    norm_num at e
    linarith
  have hg8 : g ≤ 8 := by
    have : (g:ℝ) < 9 := by linarith
    have : g < 9 := by exact_mod_cast this
    omega
  have hk12 : k ≤ 12 := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hg8
    have h : (k:ℝ) < 13 := by nlinarith [H.square_hit]
    have : k < 13 := by exact_mod_cast h
    omega
  have he := H.exp_lower (by omega)
  norm_num at he
  have hp := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (show (8:ℝ) < 5/2*r by linarith)
  norm_num at hp
  have hk' : (k:ℝ) ≤ 12 := by exact_mod_cast hk12
  linarith

noncomputable def fourBound (r : ℝ) := 23/16*(2:ℝ)^(23/8*r) + 35 - 57/2*r

theorem four_monotone : MonotoneOn fourBound (Set.Ici 2) := by
  intro r hr t _ h
  change 2 ≤ r at hr
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (5:ℝ) ≤ 23/8*r by linarith)
  norm_num at hp
  have he := NumericCore.two_rpow_ge_shift (show 23/8*r ≤ 23/8*t by linarith)
  unfold fourBound
  nlinarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]

theorem four_columns {w g r : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 1/2) (hg : 7 ≤ g)
    (hc : 33+5*(g-1)*(1-w)+(16-r)*w ≤ 28*r) :
    112/57 ≤ r ∧ (w ≤ 1/8 → 98/45 ≤ r) ∧ (w ≤ 1/256 → r ≤ 16 → g < (28*r-26)/5) := by
  have e := mul_le_mul_of_nonneg_right hg (show 0 ≤ 1-w by linarith)
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_right h.le hw]
  · intro h8
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h.le hw]
  · intro h8 hr
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 1-w by linarith),
      mul_le_mul_of_nonneg_right hr hw]

theorem four_certificate (u : ℝ) (hu : 0 ≤ u) :
    0 < 19/80*(2:ℝ)^(23/8*(9/4+u))+59-57/2*(9/4+u) := by
  have hh := shift_bound (x := 64) (t := 207/32) (u := 23/8*(9/4+u)) (by linarith)
    (by have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (show (6:ℝ) ≤ 207/32 by norm_num)
        norm_num at this
        exact this)
  linarith

end MaximalRelevantVariables.Uniqueness

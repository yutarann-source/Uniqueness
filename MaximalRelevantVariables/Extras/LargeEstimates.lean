module
public import AuditSteps
public import SmallGrid
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open NumericCore hiding large_common large_le large_gt_final g_bound r_lt_two_s aux_pow_four aux_pow_five
open Large

/- Section 19, conditional only on the indicated scalar estimates. -/
set_option maxHeartbeats 900000 in
theorem large_estimates (k c s : ℕ) (r h m P g b : ℝ) (hcs : c+s=k) (hs : 5 ≤ s)
    (hm2 : 2 ≤ m) (hm : m = 2^c) (hP : P = 2^s) (hr : 3/2 ≤ r) (hr2 : r ≤ P)
    (hh : h ≤ 2*s*r) (hg : 7 ≤ g) (cap : g-1 ≤ h)
    (budget : b*2^(r*b) ≤ 2*h)
    (lower : 3*P+12*r-15+(16-16/P*r)/m ≤ 5*P*b)
    (upper : P*b ≤ h-(1-1/m)*(g-1))
    (h19 : (3-2/P)*2^((3-2/P)*r)/2 ≤ 5*h-3+8*c-11*r) :
    s/2 < r ∧ r < 2*s ∧ (2:ℝ)^((3-2/P)*r) < 8*(k+1:ℝ) ∧
    4*r+2 < k ∧ 4*h < m ∧ g < (2*s-12/5)*r-3*P/5+17/4 := by
  let G := g-1
  have hG6 : 5 ≤ G := by unfold G;linarith
  have hm0 : 0 < m := by linarith
  have hp0 : 0 < P := by rw [hP];positivity
  have h20 : 3*m*P + 12*r*m - 15*m + 16 - 16*(r/P) ≤
      5*m*h - 5*(m-1)*G := by
    have t := mul_le_mul_of_nonneg_right (lower.trans
      (show 5*P*b ≤ 5*(h-(1-1/m)*G) by unfold G;linarith)) hm0.le
    rw [add_mul,div_mul_cancel₀ _ hm0.ne'] at t
    have he : 5*(h-(1-1/m)*G)*m = 5*m*h-5*(m-1)*G := by field_simp
    rw [he] at t
    linarith only [t,show 16/P*r = 16*(r/P) by ring]
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP32 : 32 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hr0 : 0 < r := by linarith
  have hrP0 : 0 ≤ r / P := by positivity
  have hrP : r / P ≤ r / 32 := div_le_div_of_nonneg_left hr0.le (by norm_num) hP32
  have hB2 : 3 * P + 11/2 + 12 * r - 8 * (r / P) ≤ 5 * h := by
    have h1 : m * (3 * P + 11/2 + 12 * r - 8 * (r / P)) ≤ m * (5 * h) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ G - 5),
        mul_nonneg hrP0 (by linarith : (0 : ℝ) ≤ m - 2)]
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hpoly : 5 * (s : ℝ) ^ 2 < 3 * P + 5 + 5 * s := by
    rw [hP]; exact_mod_cast aux_pow_four s hs
  have h2r : (s : ℝ) < 2 * r := by
    by_contra! hcon
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 2 * r) (by linarith : (0 : ℝ) ≤ s - 1)]
  have ha : 47 / 16 ≤ 3 - 2 / P := by
    have : 2 / P ≤ 2 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP32
    linarith
  have hbP : 3/5 + (12*r/5-3)/P ≤ b := by
    have ht := (div_le_one hp0).mpr hr2
    have hh' : 0 ≤ (16-16/P*r)/m := div_nonneg (by linarith only [ht, show 16/P*r = 16*(r/P) by ring]) hm0.le
    rw [←le_sub_iff_add_le', div_le_iff₀ hp0]
    linarith
  obtain ⟨he,hmm⟩ := Large.large_common k c s r h m P G hcs hs hm2 hm hP hr hh hG6 h19 h20
  norm_num at he
  exact ⟨by linarith,Large.r_lt_two_s s r h P b hs hP hh budget hbP,he,
    (exponential_margin ha (by linarith) he).2,hmm,
    Large.bound17 s g r h m P hr2 hp0 hh cap hm0 hmm h20⟩

end MaximalRelevantVariables.Uniqueness

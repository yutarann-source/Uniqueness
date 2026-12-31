module
public import MaximalRelevantVariables.NumericCore
public import MaximalRelevantVariables.TwoCase
/-! Sections 19–21, adapted from NumericCore for N = 3·2^k − 2. -/
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness.Large
open NumericCore hiding large_common large_le large_gt_final g_bound r_lt_two_s aux_pow_four aux_pow_five
lemma aux_pow_four (s : ℕ) (hs : 5 ≤ s) : 5 * s ^ 2 < 3 * 2 ^ s + 5 + 5 * s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_three n hn
    rw [pow_succ 2 n]; nlinarith

lemma aux_pow_five (s : ℕ) (hs : 5 ≤ s) : 40 * s ^ 2 + 205 < 12 * 2 ^ s + 165 * s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_three n (by omega)
    rw [pow_succ 2 n]; nlinarith

lemma large_common (k c s : ℕ) (r h m P G : ℝ) (hcs : c + s = k) (hs : 5 ≤ s)
    (hm2 : 2 ≤ m) (hm : m = 2 ^ c) (hP : P = 2 ^ s) (hr : 3 / 2 ≤ r) (hh : h ≤ 2 * s * r)
    (hG6 : 5 ≤ G)
    (h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 3 + 8 * c - 11 * r)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 16 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * G) :
    (2 : ℝ) ^ ((3 - 2 / P) * r) < 2 ^ 3 * (k + 1) ∧ 4 * h < m := by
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
  have hsq : (2 : ℝ) ^ (2 * r + 2) = 2 ^ r * 2 ^ r * 2 ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; ring_nf
  have hE1 : (2 : ℝ) ^ (2 * r + 2) ≤ 2 ^ ((3 - 2 / P) * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hE2 : 512 / 9 * (r - 1) ^ 2 ≤ (2 : ℝ) ^ (2 * r + 2) := by
    have h1 := two_rpow_ge_shift (t₀ := 5 / 2) (t := r) (by linarith)
    have h2 : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3) := by
      have : 0 ≤ 1 + 2 * (r - 5 / 2) / 3 := by linarith
      positivity
    have h5 := mul_le_mul h1 h1 h4 (by positivity)
    have h6 : (2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3) *
        ((2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + 2 * (r - 5 / 2) / 3)) =
        32 * (1 + 2 * (r - 5 / 2) / 3) ^ 2 := by
      rw [← h2]; ring
    rw [h6] at h5
    rw [hsq]
    nlinarith
  have hck : (c : ℝ) + s = k := by exact_mod_cast hcs
  have hE8 : (2 : ℝ) ^ ((3 - 2 / P) * r) < 2 ^ 3 * (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 2 ^ ((3 - 2 / P) * r)),
      mul_lt_mul_of_pos_right h2r (by linarith : (0 : ℝ) < 10 * r - 8), sq_nonneg (r - 79 / 40)]
  have hk : 4 * r + 2 < (k : ℝ) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r - 5 / 2)
      (by linarith : (0 : ℝ) ≤ 512 * r - 32)]
  have hc' : 2 * r + 2 < (c : ℝ) := by linarith
  have h2rr : 2 * r ≤ (2 : ℝ) ^ r := two_mul_le_two_rpow (by linarith)
  have hm' : (2 : ℝ) ^ (2 * r + 2) < m := by
    rw [hm, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc'
  have hrr : 16 * r ^ 2 ≤ (2 : ℝ) ^ (2 * r + 2) := by
    rw [hsq]
    nlinarith [mul_le_mul h2rr h2rr (by linarith) (by positivity)]
  refine ⟨hE8, ?_⟩
  nlinarith [mul_lt_mul_of_pos_right h2r hr0]

lemma g_bound (r h m P G : ℝ) (hr2 : r ≤ P) (hP : 0 < P) (hGh : G ≤ h)
    (hm : 0 < m) (hhm : 4 * h < m)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 16 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * G) :
    G < h - 3 * P / 5 - 12 * r / 5 + 13 / 4 := by
  have hrP : r / P ≤ 1 := (div_le_one hP).mpr hr2
  by_contra! hcon
  nlinarith [mul_le_mul_of_nonneg_left hcon hm.le]

lemma bound17 (s : ℕ) (g r h m P : ℝ) (hr2 : r ≤ P) (hP : 0 < P)
    (hh : h ≤ 2 * s * r) (hgh : g - 1 ≤ h) (hm : 0 < m) (hhm : 4 * h < m)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 16 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 1)) :
    g < (2 * s - 12 / 5) * r - 3 * P / 5 + 17 / 4 := by
  linarith [g_bound r h m P (g - 1) hr2 hP hgh hm hhm h20]

lemma gap20 (s : ℕ) (g r P : ℝ) (hs : 5 ≤ s) (hP : P = 2 ^ s) (hrs : r ≤ s)
    (hgb : g < (2 * s - 12 / 5) * r - 3 * P / 5 + 17 / 4) :
    g + 6 < 2 * ((3 - 2 / P) * r) := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP32 : 32 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hP0 : 0 < P := by linarith
  have hrP : r / P ≤ s / 32 :=
    (div_le_div_of_nonneg_right hrs hP0.le).trans
      (div_le_div_of_nonneg_left (by linarith) (by norm_num) hP32)
  have hpoly : 40 * (s : ℝ) ^ 2 + 205 < 12 * P + 165 * s := by
    rw [hP]; exact_mod_cast aux_pow_five s hs
  rw [show (3 - 2 / P) * r = 3 * r - 2 * (r / P) by ring]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - r) (by linarith : (0 : ℝ) ≤ 2 * s - 42 / 5)]

lemma large_le (k s g : ℕ) (r mP : ℝ) (hs : 5 ≤ s)
    (hP : mP = 2 ^ s) (hrs : r ≤ s)
    (hgb : (g : ℝ) < (2 * s - 12 / 5) * r - 3 * mP / 5 + 17 / 4)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ g)
    (hE : (2 : ℝ) ^ ((3 - 2 / mP) * r) < 2 ^ 3 * (k + 1)) : False := by
  refine final_contra (j := 3) hG hE ?_
  push_cast
  linarith [gap20 s g r mP hs hP hrs hgb]

lemma r_lt_two_s (s : ℕ) (r h P b : ℝ) (hs : 5 ≤ s) (hP : P = 2 ^ s) (hh : h ≤ 2 * s * r)
    (hb : b * 2 ^ (r * b) ≤ 2 * h) (hbP : 3 / 5 + (12 * r / 5 - 3) / P ≤ b) : r < 2 * s := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP0 : 0 < P := by rw [hP]; positivity
  by_contra! h2s
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < (12 * r / 5 - 3) / P := div_pos (by linarith) hP0
  have hPu : P * ((12 * r / 5 - 3) / P) = 12 * r / 5 - 3 := by field_simp
  have h1 := mul_two_rpow_mono (x := 3 / 5 + (12 * r / 5 - 3) / P) (by positivity) hbP hr0.le
  have h2 : (2 : ℝ) ^ (r * (3 / 5 + (12 * r / 5 - 3) / P)) =
      2 ^ (3 * r / 5) * 2 ^ (r * ((12 * r / 5 - 3) / P)) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  have h3 := lt_two_rpow (r * ((12 * r / 5 - 3) / P))
  have h4 : 2 * P ≤ (2 : ℝ) ^ (3 * r / 5) := by
    have : (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ)) ≤ 2 ^ (3 * r / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast, pow_succ, ← hP] at this; linarith
  have h5 : 3 / 5 * (2 * P) * (r * ((12 * r / 5 - 3) / P)) ≤
      (3 / 5 + (12 * r / 5 - 3) / P) * 2 ^ (3 * r / 5) *
        2 ^ (r * ((12 * r / 5 - 3) / P)) :=
    mul_le_mul (mul_le_mul (by linarith) h4 (by positivity) (by positivity)) h3.le
      (by positivity) (by positivity)
  have h6 : 6 / 5 * r * (12 * r / 5 - 3) ≤ 4 * s * r := by
    rw [mul_assoc _ (2 ^ (3 * r / 5) : ℝ), ← h2] at h5
    have e : 3 / 5 * (2 * P) * (r * ((12 * r / 5 - 3) / P)) =
        6 / 5 * r * (P * ((12 * r / 5 - 3) / P)) := by ring
    rw [e, hPu] at h5
    linarith
  nlinarith [mul_pos hr0 (show (0 : ℝ) < 72 / 25 * r - 18 / 5 - 4 * s by linarith)]

-- W(s) >= 72 in subtraction-free natural arithmetic, attained at six.
theorem W_min : (∀ s : ℕ, 5 ≤ s → 20*s^2+72 ≤ 3*2^s+100*s) ∧
    20*(6:ℕ)^2+72 = 3*2^6+100*6 := by
  refine ⟨?_,by norm_num⟩
  intro s hs
  rcases Nat.eq_or_lt_of_le hs with rfl | hs6
  · norm_num
  have h : 6 ≤ s := hs6
  clear hs hs6
  induction s, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_pow_six n hn
    rw [pow_succ 2 n]
    nlinarith

-- Bound from the printed two-group demand without using the final contradiction.
theorem eight_d {k c s : ℕ} {r h : ℝ} (split : c+s=k) (hs : 5 ≤ s)
    (hrs : (s:ℝ) < r) (cap : h ≤ 2*s*r)
    (columns : 19/16*(2:ℝ)^(19/5*r) ≤ 5*h - 3 + 8*c - 11*r) :
    10*r^2 < 3/16*(2:ℝ)^(19/5*r) ∧ (2:ℝ)^(19/5*r) < 8*(k+1:ℝ) := by
  have hs' : (5:ℝ) ≤ s := by exact_mod_cast hs
  have hr : 5 < r := by linarith
  have pow := pow_le_pow_left₀ (show 0 ≤ 2*r by linarith)
    (two_mul_le_two_rpow (by linarith : 2 ≤ r)) 3
  have cmp : (2:ℝ)^(3*r+1) ≤ 2^(19/5*r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ex : (2:ℝ)^(3*r) = (2^r)^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),ex,Real.rpow_one] at cmp
  have excess : 10*r^2 < 3/16*(2:ℝ)^(19/5*r) := by
    nlinarith [mul_pos (sq_pos_of_pos (by linarith : 0 < r)) (show 0 < r-5 by linarith)]
  have split' : (c:ℝ)+s=k := by exact_mod_cast split
  exact ⟨excess,by nlinarith [mul_lt_mul_of_pos_right hrs (by linarith : 0 < r)]⟩

theorem final_gap {s : ℕ} {r g : ℝ} (hs : 5 ≤ s) (hr : r < 2*s)
    (bound : g < (2*s-12/5)*r - 3*2^s/5 + 17/4) :
    183/40 < 19*r/5 - g/2 := by
  have w : 20*(s:ℝ)^2+72 ≤ 3*2^s+100*s := by exact_mod_cast W_min.1 s hs
  have hs' : (5:ℝ) ≤ s := by exact_mod_cast hs
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s-5) (show (0:ℝ) ≤ 2*s-r by linarith)]

lemma large_gt_final (k c s g : ℕ) (r h m P : ℝ) (hcs : c + s = k) (hs : 5 ≤ s)
    (hP : P = 2 ^ s) (hrs : (s : ℝ) < r) (hr2s : r < 2 * s) (hr2 : r ≤ P)
    (hh : h ≤ 2 * s * r) (hgh : (g : ℝ) - 1 ≤ h) (hm : 0 < m) (hhm : 4 * h < m)
    (hG : ((k : ℝ) + 3) ^ 2 < 2 ^ g)
    (hX : 19 / 16 * (2 : ℝ) ^ (19 / 5 * r) ≤ 5 * h - 3 + 8 * c - 11 * r)
    (h20 : 3 * m * P + 12 * r * m - 15 * m + 16 - 16 * (r / P) ≤
      5 * m * h - 5 * (m - 1) * (g - 1)) : False := by
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hP0 : 0 < P := by rw [hP]; positivity
  have hr0 : 0 < r := by linarith
  have hgb := bound17 s g r h m P hr2 hP0 hh hgh hm hhm h20
  rw [hP] at hgb
  have gap := final_gap hs hr2s hgb
  have upper := (eight_d hcs hs hrs hh hX).2
  refine final_contra (j := 3) hG (by norm_num; exact upper) ?_
  push_cast
  linarith

set_option maxHeartbeats 1200000 in
theorem exclude_large {k s c g h : ℕ} {r b : ℝ} (H : Constraints k c s h g r b)
    (hs : 5 ≤ s) : False := by
  have hgh := H.hitCap
  have hc := H.common_pos
  have hcs := H.splitDegree.symm
  have hck : (c:ℝ)+s = k := by exact_mod_cast hcs
  have hr := H.lowerR
  have hr0 : 0 ≤ r := by linarith
  have hh := H.support
  have hG := pow_lt_pow_left₀ H.hitting (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (g:ℝ)/2*((2:ℕ):ℝ) = g by push_cast; ring, Real.rpow_natCast] at hG
  have hk6 : (6:ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
  have hg7 : 6 < g := lt_of_lt_two_pow hG (by norm_num; nlinarith)
  have hg : (5:ℝ) ≤ g-1 := by
    have hu : (7:ℝ) ≤ g := by exact_mod_cast (show 7 ≤ g from hg7)
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 ^ c := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ s := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by
    have := le_two_pow_of_le hm hc; norm_num at this; linarith
  have hm0 : 0 < m := by linarith
  have hp0 : 0 < P := by rw [hP]; positivity
  have hu := H.columnUpper hc
  have hl := H.columnLower hc
  dsimp at hu
  rw [←hm, ←hP] at hu
  rw [←hm, ←hP] at hl
  have hr2 := H.upperR
  rw [←hP] at hr2
  have h20 : 3*m*P + 12*r*m - 15*m + 16 - 16*(r/P) ≤
      5*m*h - 5*(m-1)*(g-1) := by
    have t := mul_le_mul_of_nonneg_right (hl.trans
      (show 5*P*b ≤ 5*((h:ℝ)-(1-1/m)*(g-1)) by linarith)) hm0.le
    rw [add_mul, div_mul_cancel₀ _ hm0.ne'] at t
    have he : 5*((h:ℝ)-(1-1/m)*(g-1))*m = 5*m*h-5*(m-1)*(g-1) := by field_simp
    rw [he] at t
    linarith only [t, show 16/P*r = 16*(r/P) by ring]
  have h16 : 16/(2:ℝ)^k ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) H.lowerK
    norm_num at ht ⊢
    exact ht
  have hmul := mul_le_mul_of_nonneg_right h16 hr0
  have h19 : (3-2/P)*2^((3-2/P)*r)/2 ≤ 5*h - 3 + 8*c - 11*r := by
    have ht := H.spectral hc
    dsimp at ht
    rw [←hP, Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at ht
    linarith
  obtain ⟨hE, hhm⟩ := large_common k c s r h m P (g-1) hcs hs hm2 hm hP hr hh hg h19 h20
  rcases le_or_gt r (s:ℝ) with hrs | hrs
  · exact large_le k s g r P hs hP hrs (bound17 s g r h m P hr2 hp0 hh hgh hm0 hhm h20) hG hE
  have hbP : 3/5 + (12*r/5-3)/P ≤ b := by
    have ht := (div_le_one hp0).mpr hr2
    have hh' : 0 ≤ (16-16/P*r)/m := div_nonneg (by linarith only [ht, show 16/P*r = 16*(r/P) by ring]) hm0.le
    rw [←le_sub_iff_add_le', div_le_iff₀ hp0]
    linarith
  have hbud := H.budget hc
  rw [mul_comm b r] at hbud
  have hr2s := r_lt_two_s s r h P b hs hP hh hbud hbP
  have hx := H.twoGroups hc hrs hs
  rw [show 19*r/5 = 19/5*r by ring] at hx
  exact large_gt_final k c s g r h m P hcs hs hP hrs hr2s hr2 hh hgh hm0 hhm hG (by linarith) h20

#print axioms exclude_large
end MaximalRelevantVariables.Uniqueness.Large

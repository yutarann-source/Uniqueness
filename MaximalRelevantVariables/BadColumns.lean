module
public import MaximalRelevantVariables.NumericCore
public import MaximalRelevantVariables.TwoCase

/-! Derivation of the numerical constraints from column counts, with N = 3·2^k − 2. -/
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset NumericCore
set_option maxHeartbeats 2400000 in
theorem column_constraints {α : Type*} (k s c h g N Rk : ℕ) (r : ℝ)
    (hcs : c + s = k) (hs : 2 ≤ s) (hc : 1 ≤ c)
    (hRk : (Rk : ℝ) + 2 = 3 * 2 ^ (k - 1))
    (hN : (3 : ℝ) * 2 ^ k - 2 = N)
    (hr : 3 / 2 ≤ r) (hr2 : r ≤ 2 ^ s)
    (hh : (h : ℝ) ≤ 2 * s * r)
    (hinf : (N : ℝ) * r ≤ (k + 1) * 2 ^ k)
    (h13 : ((k : ℝ) + 3) ^ 2 < 2 ^ g) (hk4 : 4 ≤ k) (grid : ∃ z : ℤ, (2:ℝ)^s*r = 2*z)
    (C D : Finset α) (hDC : D ⊆ C) (dd t : α → ℕ) (inf : α → ℝ)
    (hC : (N : ℝ) - 2 * (2 ^ c - 1) ≤ C.card)
    (hsum : ∑ y ∈ C, inf y / dd y ≤ 1)
    (hinfy : ∀ y ∈ C, r ≤ 2 ^ k * inf y)
    (hdd : ∀ y ∈ C, 1 ≤ dd y)
    (hdt : ∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y)
    (hDt : ∑ y ∈ D, (t y : ℝ) ≤ 2 ^ c * h)
    (hCt : ∑ y ∈ C, (t y : ℝ) ≤
      2 ^ c * (h + 1 + 4 * (2 * Rk * (1 - r / 2 ^ k) - (N - 1 - 2 * c - h))))
    (hrem : 5 * ((N : ℝ) + 2 - D.card - 3 * 2 ^ c) ≤ 8 * Rk * (1 - r / 2 ^ s))
    (hgh : (g : ℝ) - 1 ≤ h) (hf : h = ⌊2 * (s : ℝ) * r⌋₊)
    (hD : (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 1)) : Constraints k c s h g r (D.card / (2:ℝ)^k) := by
  have hr0 : 0 < r := by linarith
  have hkc : (c:ℝ) + s = k := by exact_mod_cast hcs
  have hnn : ∀ y ∈ C, 0 ≤ inf y / dd y := fun y hy => by
    have h1 := hinfy y hy
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have h3 : 0 ≤ inf y := by
      by_contra! h4
      linarith only [h1,hr0,mul_neg_of_pos_of_neg h2 h4]
    exact div_nonneg h3 (Nat.cast_nonneg _)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 ^ c := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ s := ⟨_, rfl⟩
  have hMmP : M = m * P := by rw [hM, hm, hP, ← pow_add, hcs]
  have hM16 : 16 ≤ M := by
    have := le_two_pow_of_le hM hk4; norm_num at this; linarith
  have hm2 : 2 ≤ m := by
    have := le_two_pow_of_le hm hc; norm_num at this; linarith
  have hP4 : 4 ≤ P := by
    have := le_two_pow_of_le hP hs; norm_num at this; linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  have hP0 : 0 < P := by linarith
  have hMne : M ≠ 0 := hM0.ne'
  have hPne : P ≠ 0 := hP0.ne'
  have hRk2 : 2 * (Rk : ℝ) = 3 * M - 4 := by
    have : M = 2 * 2 ^ (k - 1) := by rw [hM, ← pow_succ']; congr 1; omega
    linarith
  rw [← hM] at hN hinf
  rw [← hP] at hr2
  rw [← hm] at hC hDt hD
  rw [← hm, ← hM] at hCt
  rw [← hm, ← hP] at hrem
  have hT : ∑ y ∈ C, (t y : ℝ) ≤ m * (5 * h - 3 + 8 * c - 12 * r + 16 * (r / M)) := by
    have e1 : 2 * (Rk : ℝ) * (1 - r / M) = 3 * M - 4 - 3 * r + 4 * (r / M) := by
      rw [hRk2]; field_simp; ring
    refine hCt.trans (mul_le_mul_of_nonneg_left ?_ hm0.le)
    rw [e1]
    linarith
  have ha0 : 0 ≤ 3 - 2 / P := by
    have : 2 / P ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP4
    linarith
  have hCa : 3 - 2 / P ≤ C.card / M := by
    rw [le_div_iff₀ hM0]
    have : 2 / P * M = 2 * m := by rw [hMmP]; field_simp
    linarith only [this,hC,hN]
  have h18 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m ≤ 2 * ∑ y ∈ C, (t y : ℝ) := by
    have hcb := column_bound k c hr0 one_pos C dd t inf hinfy hdd hdt hsum
    rw [mul_one, pow_succ, ← hM, ← hm] at hcb
    have hmono := mul_two_rpow_mono ha0 hCa hr0.le
    rw [mul_comm r (3 - 2 / P)] at hmono
    have e : r * (C.card : ℝ) / M = r * (C.card / M) := by ring
    rw [e] at hcb
    have key : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m * M ≤
        2 * (∑ y ∈ C, (t y : ℝ)) * M := by
      calc (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) * m * M
          ≤ (C.card / M) * 2 ^ (r * (C.card / M)) * m * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hm0.le) hM0.le
        _ = C.card * 2 ^ (r * (C.card / M)) * m := by field_simp
        _ ≤ M * 2 * ∑ y ∈ C, (t y : ℝ) := hcb
        _ = 2 * (∑ y ∈ C, (t y : ℝ)) * M := by ring
    exact le_of_mul_le_mul_right key hM0
  have h19 : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 ≤ 5 * h - 3 + 8 * c - 12 * r + 16 * (r / M) := by
    have : (3 - 2 / P) * 2 ^ ((3 - 2 / P) * r) / 2 * m ≤ (5 * h - 3 + 8 * c - 12 * r + 16 * (r / M)) * m := by
      linarith
    exact le_of_mul_le_mul_right this hm0
  have h20 : 3 * m * P + 12 * r * m - 15 * m + 16 - 16 * (r / P) ≤ 5 * (D.card : ℝ) := by
    have e : 8 * (Rk : ℝ) * (1 - r / P) = 12 * m * P - 16 - 12 * r * m + 16 * (r / P) := by
      have h8 : 8 * (Rk : ℝ) = 12 * (m * P) - 16 := by rw [← hMmP]; linarith
      rw [h8]; field_simp; ring
    rw [e] at hrem
    linarith
  refine ⟨hcs.symm,hk4,hs,hr,by rwa [← hP],?_,?_,hh,?_,by omega,?_,?_,?_,?_,hf,hgh,?_⟩
  · obtain ⟨z,hz⟩ := grid
    exact ⟨2*z,by push_cast; exact hz⟩
  · rw [← hM]
    apply le_of_mul_le_mul_right _ hM0
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hMne, hN, mul_comm r]
    exact hinf
  · by_contra! h
    have hu := pow_le_pow_left₀ (by positivity) h 2
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (g:ℝ)/2 * ((2:ℕ):ℝ) = g by push_cast; ring, Real.rpow_natCast] at hu
    exact h13.not_ge hu
  · intro _
    dsimp
    rw [← hP, ← hM, Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
    have he : 16/M*r = 16*(r/M) := by ring
    linarith
  · intro _
    have ht := column_bound k c hr0 one_pos D dd t inf
      (fun y hy => hinfy y (hDC hy)) (fun y hy => hdd y (hDC hy))
      (fun y hy => hdt y (hDC hy)) ((sum_le_sum_of_subset_of_nonneg hDC
        (fun y hy _ => hnn y hy)).trans hsum)
    rw [mul_one, pow_succ, ← hM, ← hm] at ht
    rw [← hM, show D.card / M * r = r * D.card / M by ring, div_mul_eq_mul_div,
      div_le_iff₀ hM0]
    apply le_of_mul_le_mul_right _ hm0
    linarith [mul_le_mul_of_nonneg_left hDt hM0.le]
  · intro _
    rw [← hP, ← hm, ← hM, hMmP,
      show 5 * P * (D.card / (m * P)) = 5 * D.card / m by field_simp,
      le_div_iff₀ hm0]
    rw [add_mul, div_mul_cancel₀ _ hm0.ne']
    linarith only [h20,show 16/P*r = 16*(r/P) by ring]
  · intro _
    dsimp
    rw [← hP, ← hm, ← hM, hMmP,
      show P * (D.card / (m * P)) = D.card / m by field_simp, div_le_iff₀ hm0]
    convert hD using 1
    field_simp
  · intro _ hsr hs5
    have hs' : (5:ℝ) ≤ s := by exact_mod_cast hs5
    have hr5 : 5 < r := by linarith
    have hP32 : 32 ≤ P := by
      have := le_two_pow_of_le hP hs5
      norm_num at this
      exact this
    have hCC : 47/16 * (2:ℝ)^k ≤ C.card := by
      rw [← hM]
      linarith only [hC,hN,hMmP,mul_le_mul_of_nonneg_left hP32 hm0.le]
    have hDD : 9/16 * (2:ℝ)^k ≤ D.card := by
      rw [← hM]
      have hu := (div_le_iff₀ hP0).mpr (show r ≤ 1 * P by linarith)
      linarith only [h20,hMmP,hu,hm0,hM0,mul_lt_mul_of_pos_right hr5 hm0]
    have hsub := subset_columns k c r h hk4 hr5 (by linarith only [hh,mul_lt_mul_of_pos_right hsr hr0]) C D hDC dd t inf
      hCC hDD hsum hinfy hdd hdt (by rwa [← hm])
    rw [← hm, show 19/5*r = 19*r/5 by ring] at hsub
    rw [← hM]
    apply le_of_mul_le_mul_right _ hm0
    have he : 8 * k - 3 - 8 * s + 5 * h - (12 - 16 / M) * r =
        5 * h - 3 + 8 * c - 12 * r + 16 * (r / M) := by rw [← hkc]; ring
    rw [he, mul_comm (5 * (h:ℝ) - 3 + 8 * c - 12 * r + 16 * (r / M)) m]
    exact hsub.trans hT

#print axioms column_constraints
end MaximalRelevantVariables.Uniqueness

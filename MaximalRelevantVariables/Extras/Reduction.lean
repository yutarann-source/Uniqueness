module
public import Solution
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness

theorem minimum_influence_branch {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hd : 1 ≤ d)
    (ih : ∀ j, 1 ≤ j → j < d → UniqueAt j) (hf : IsMax d f)
    {i : ι} (hi : i ∈ relSet f) (hl : infl f i < (3:ℝ)/2 / 2^(d-1)) :
    CanonicalOn f d := by
  by_cases h : d = 1
  · subst d
    exact generic_unique unique_one hf hd
  obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2,by omega⟩
  rw [show k+2-1=k+1 by omega,lt_div_iff₀ (by positivity)] at hl
  by_contra hn
  linarith [bad_influence ih (show Bad (k+2) f from ⟨hf,hn⟩) hi]

theorem column_reduction {k c s h g : ℕ} {r b : ℝ} (H : Constraints k c s h g r b) :
    let m := (2:ℝ)^c
    let P := (2:ℝ)^s
    let D := 10*(s:ℝ)-12+16/(P*m)
    h = ⌊2*(s:ℝ)*r⌋₊ ∧
    3*P+12*r-15+(16-16*r/P)/m+5*(1-1/m)*((g:ℝ)-1) ≤ 10*s*r ∧
    0 < D ∧ (3*P-15+5*((g:ℝ)-1)+(16-5*((g:ℝ)-1))/m)/D ≤ r ∧
    ∀ u : ℝ, 0 ≤ u → 1+2*u/3 ≤ (2:ℝ)^u := by
  intro m P D
  have hp : 0 < P := by unfold P;positivity
  have hm : 0 < m := by unfold m;positivity
  have hs : (2:ℝ) ≤ s := by exact_mod_cast H.lowerS
  have hd : 0 < D := by
    unfold D
    linarith [show 0 < 16/(P*m) by positivity]
  have hl := H.columnLower H.common_pos
  have hu := H.columnUpper H.common_pos
  dsimp only at hu
  have hc : 3*P+12*r-15+(16-16*r/P)/m+5*(1-1/m)*((g:ℝ)-1) ≤ 10*s*r := by
    unfold P m
    simp only [div_eq_mul_inv] at hl hu ⊢
    linarith [H.support]
  refine ⟨H.floorEq,hc,hd,(div_le_iff₀ hd).mpr ?_,fun _ h => NumericCore.one_add_le_two_rpow h⟩
  unfold D
  simp only [div_eq_mul_inv,mul_inv] at hc ⊢
  linarith

end MaximalRelevantVariables.Uniqueness

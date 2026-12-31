module

public import MaximalRelevantVariables.ZeroCommon

@[expose] public section

namespace MaximalRelevantVariables.Uniqueness

/-- Numerical constraints, with m = 2^c and d = k + 1 substituted.
Real r,b give a relaxation of the rational system. -/
structure Constraints (k c s h g : ℕ) (r b : ℝ) : Prop where
  splitDegree : k = c + s
  lowerK : 4 ≤ k
  lowerS : 2 ≤ s
  lowerR : 3 / 2 ≤ r
  upperR : r ≤ 2 ^ s
  grid : ∃ z : ℤ, (2 : ℝ) ^ s * r = z
  influence : r * (3 - 2 / (2 : ℝ) ^ k) ≤ k + 1
  support : (h : ℝ) ≤ 2 * s * r
  hitting : (k : ℝ) + 3 < (2 : ℝ) ^ ((g : ℝ) / 2)
  zeroCase : c = 0 →
    3 * (2 : ℝ) ^ k + 1 + (12 - 16 / (2 : ℝ) ^ k) * r ≤ 5 * h
  spectral : 0 < c →
    let a : ℝ := 3 - 2 / (2 : ℝ) ^ s
    a * (2 : ℝ) ^ (a * r - 1) + 3 + 8 * s - 5 * h +
      (12 - 16 / (2 : ℝ) ^ k) * r ≤ 8 * k
  budget : 0 < c → b * (2 : ℝ) ^ (b * r) ≤ 2 * h
  columnLower : 0 < c →
    3 * (2 : ℝ) ^ s + 12 * r - 15 + (16 - 16 / (2 : ℝ) ^ s * r) / 2 ^ c ≤
      5 * (2 : ℝ) ^ s * b
  columnUpper : 0 < c →
    let L : ℝ := (g : ℝ) - 1
    (2 : ℝ) ^ s * b ≤ h - (1 - 1 / (2 : ℝ) ^ c) * L
  floorEq : h = ⌊2 * (s : ℝ) * r⌋₊
  hitCap : (g : ℝ) - 1 ≤ h
  twoGroups : 0 < c → (s : ℝ) < r → 5 ≤ s →
    19 / 16 * (2 : ℝ) ^ (19 * r / 5) ≤
      8 * k - 3 - 8 * s + 5 * h - (12 - 16 / (2 : ℝ) ^ k) * r

theorem Constraints.common_pos {k c s h g : ℕ} {r b : ℝ}
    (H : Constraints k c s h g r b) : 0 < c := by
  by_contra! hle
  have hc : c = 0 := by omega
  have he := H.splitDegree
  have hs : s = k := by omega
  subst s
  exact exclude_zero_common k r h H.lowerK H.lowerR H.grid H.influence H.support (H.zeroCase hc)

end MaximalRelevantVariables.Uniqueness

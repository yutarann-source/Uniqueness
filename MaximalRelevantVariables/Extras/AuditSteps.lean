module
public import Solution
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness

theorem saved_units {h g s : ℕ} {r : ℝ} (hg : 6 ≤ g) (hr : 3/2 ≤ r)
    (hb : h + (r-1)*((g:ℝ)-2) ≤ 2*s*r) :
    h+2 ≤ ⌊2*s*r⌋₊ := by
  apply Nat.le_floor
  push_cast
  have hh : (6:ℝ) ≤ g := by exact_mod_cast hg
  nlinarith

theorem grid_rounding {g r m : ℝ} (hg : 10 ≤ g) (hm : 64 ≤ m)
    (hc : (9+5*(g-1)+(16-5*(g-1))/m)/(18+2/m) ≤ r)
    (hz : ∃ z : ℤ, 8*r = z) : 3427/1154 ≤ r ∧ 3 ≤ r := by
  have hp : 0 < m := by linarith
  have hb : 3427/1154 ≤ r := by
    refine le_trans ?_ hc
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    nlinarith
  obtain ⟨z,hz⟩ := hz
  have hi := discrete_lower z 23 (by push_cast; linarith)
  exact ⟨hb,by push_cast at hi; linarith⟩

theorem exponential_margin {k : ℕ} {a r : ℝ} (ha : 47/16 ≤ a) (hr : 5/2 ≤ r)
    (he : (2:ℝ)^(a*r) < 8*(k+1:ℝ)) :
    128*(1+47*(r-5/2)/24) < (2:ℝ)^(a*r) ∧ 4*r+2 < k := by
  have h := shift_bound (t := 7) (u := a*r) (x := 128) (by nlinarith) (by norm_num)
  have h' : 128*(1+47*(r-5/2)/24) < (2:ℝ)^(a*r) := by nlinarith
  exact ⟨h', by linarith⟩

end MaximalRelevantVariables.Uniqueness
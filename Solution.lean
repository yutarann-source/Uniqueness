module
public import MaximalRelevantVariables.BadData
public import MaximalRelevantVariables.BadColumns
public import MaximalRelevantVariables.BadSmall
public import MaximalRelevantVariables.BadLarge

/-! Theorem 1 of the uniqueness manuscript. -/
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness

theorem uniqueness : UniquenessTheorem := by
  by_contra hn
  obtain ⟨k,hS,cfg,hk,-⟩ := first_optimized hn
  obtain ⟨s,c,h,g,r,α,_,_,C,D,dd,t,inf,hcs,hs,hc,hr,hr2,hh,hinf,hG,hgrid,hgh,hf,
    hDC,hC,hsum,hinfy,hdd,hdt,hDt,hCt,hrem,hD⟩ := section_data hS cfg
  have hR : (R k : ℝ) + 2 = 3 * 2^(k-1) := by
    exact_mod_cast exact_size k hS.one_le
  have hN : (3:ℝ) * 2^k - 2 = R (k+1) := by
    have hu : (R (k+1) : ℝ) + 2 = 3 * 2^k := by
      exact_mod_cast exact_size (k+1) (by omega)
    linarith
  have H := column_constraints k s c h g (R (k+1)) (R k) r hcs hs hc hR hN hr hr2
    hh hinf hG hk hgrid C D hDC dd t inf hC hsum hinfy hdd hdt hDt hCt hrem hgh hf hD
  have h2 := H.ne_two
  have h3 := H.ne_three hgrid
  have h4 := H.ne_four hgrid
  exact Large.exclude_large H (by omega)

#print axioms uniqueness
end MaximalRelevantVariables.Uniqueness

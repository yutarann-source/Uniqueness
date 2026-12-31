module
public import Solution
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset

lemma parity_size_upper {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) :
    (relSet (parityFun d f)).card ≤ (relSet f).card + 1 := by
  let A := (relSet f).map (Function.Embedding.inl (β := Unit))
  have sub : relSet (parityFun d f) ⊆ insert (.inr ()) A := by
    rintro (i|i) hi
    · rw [← infl_pos_iff,infl_parityFun_inl,infl_pos_iff] at hi
      exact mem_insert_of_mem (mem_map.mpr ⟨i,hi,rfl⟩)
    · simp
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp [A]))

/-- Strengthening of lemma3_construction using both bounds on the last parity step. -/
theorem exact_lift {ι : Type} [Fintype ι] [DecidableEq ι] (u : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hu : DegLE (toReal u) d) {i : ι} (hi : i ∈ relSet u)
    (hmin : ∀ j ∈ relSet u, localDeg (toReal u) i ≤ localDeg (toReal u) j)
    (ha : localDeg (toReal u) i < d) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : (κ → ℤˣ) → ℤˣ) (i' : κ),
      DegLE (toReal F) d ∧
      spot d (toReal u) + 2 ^ (d - localDeg (toReal u) i) = (relSet F).card ∧
      infl F i' * 2 ^ d = infl u i * 2 ^ localDeg (toReal u) i ∧
      (rel (deriv i' (toReal F))).card ≤
        (rel (deriv i (toReal u))).card + (d - localDeg (toReal u) i) + 1 ∧
      ∃ T, i' ∈ T ∧ fourier (toReal F) T ≠ 0 ∧
        T.card = localDeg (toReal u) i + (d + localDeg (toReal u) i) % 2 ∧
        ∃ U, i ∈ U ∧ U.card = localDeg (toReal u) i ∧
          fourier (toReal F) T * 2 ^ (d - localDeg (toReal u) i) = fourier (toReal u) U := by
  obtain ⟨m, hm⟩ : ∃ m, d = localDeg (toReal u) i + m + 1 :=
    ⟨d - localDeg (toReal u) i - 1, by omega⟩
  obtain ⟨κ, hκ, hκ', h, i₁, hdeg, hall, hspot, hinfl, hrel, keep, S, -, hS, hSc⟩ :=
    lemma3_iter m u hm hu hmin hi rfl
  have hdm : d - localDeg (toReal u) i = m + 1 := by omega
  have hcard : spot d (toReal u) + 2 ^ (d - localDeg (toReal u) i) =
      (relSet (parityFun d h)).card := by
    have h1 := card_relSet_lt_parityFun (d := d) hS (by omega)
    have h2 := spot_eq_card_relSet h hall
    have h3 := parity_size_upper d h
    rw [hdm]
    omega
  have hinf : infl (parityFun d h) (Sum.inl i₁) * 2 ^ d =
      infl u i * 2 ^ localDeg (toReal u) i := by
    rw [infl_parityFun_inl, ← hinfl, hm]
    ring
  have hrelF : (rel (deriv (Sum.inl i₁) (toReal (parityFun d h)))).card ≤
      (rel (deriv i (toReal u))).card + (d - localDeg (toReal u) i) + 1 := by
    have h1 := card_le_card (rel_deriv_parityFun_subset d h i₁)
    have h2 := card_insert_le (Sum.inr () : κ ⊕ Unit)
      ((rel (deriv i₁ (toReal h))).map Function.Embedding.inl)
    rw [card_map] at h2
    rw [hdm]
    omega
  obtain ⟨U, hiU, hU, huSize⟩ := exists_localDeg_eq ((occurs_toReal_iff u i).mpr hi)
  obtain ⟨T, hiT, hT, htSize, hcoef⟩ := keep U hiU hU
  refine ⟨κ ⊕ Unit, inferInstance, inferInstance, parityFun d h, Sum.inl i₁,
    degLE_parityFun hdeg, hcard, hinf, hrelF, parityMask d T, ?_, ?_, ?_, U, hiU, huSize, ?_⟩
  · exact (mem_parityMask_inl d T i₁).mpr hiT
  · rwa [fourier_parityFun_parityMask]
  · unfold parityMask
    split
    · rw [card_insert_of_notMem (by simp), card_map]
      omega
    · rw [card_map]
      omega

  · rwa [fourier_parityFun_parityMask, hdm]


theorem deficit_equality {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℤˣ) → ℤˣ) {d t : ℕ} (hu : DegLE (toReal u) d) {i : ι}
    (hi : i ∈ relSet u) (ht : 1 ≤ t) (hdeg : localDeg (toReal u) i + t ≤ d)
    (heq : spot d (toReal u) + 2 ^ t = R d) :
    localDeg (toReal u) i + t = d ∧
    (∀ j ∈ relSet u, localDeg (toReal u) i ≤ localDeg (toReal u) j) ∧
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : (κ → ℤˣ) → ℤˣ) (j : κ),
      IsMax d F ∧ j ∈ relSet F ∧ infl F j * 2 ^ t = infl u i ∧
      (rel (deriv j (toReal F))).card ≤ (rel (deriv i (toReal u))).card + t + 1 ∧
      (2 ≤ t → ¬ PureLevel (toReal F) d ∧ ¬ CanonicalOn F d) := by
  obtain ⟨he,κ,_,_,F,j,hF,hj,hI,hR,T,_,hT,hsize,_⟩ := lemma3_eq_tracked u hu hi ht hdeg heq
  refine ⟨he,?_,κ,_,_,F,j,hF,hj,hI,hR,?_⟩
  · intro l hl
    by_contra! h
    have hh := lemma3_bound u hu hl (t := t+1) (by omega) (by omega)
    rw [pow_succ] at hh
    have : 0 < (2:ℕ)^t := by positivity
    omega
  · intro h
    have np : ¬ PureLevel (toReal F) d := fun hp => hT (hp T (by omega))
    exact ⟨np,fun hc => np (hc.pure (by omega))⟩

end MaximalRelevantVariables.Uniqueness

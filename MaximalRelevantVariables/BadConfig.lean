module

public import MaximalRelevantVariables.Config
public import MaximalRelevantVariables.Bad
public import MaximalRelevantVariables.Numerical
public import MaximalRelevantVariables.Extremizers

@[expose] public section

namespace MaximalRelevantVariables.Uniqueness

open Finset

lemma of_comap {ι κ : Type} (e : ι ≃ κ) (g : (ι → ℤˣ) → ℤˣ) {d : ℕ}
    (hc : CanonicalOn (comap e g) d) : CanonicalOn g d := by
  obtain ⟨l, σ, hl⟩ := hc
  refine ⟨l.trans e.symm.toEmbedding, σ, fun x => ?_⟩
  simpa [comap] using hl (fun j => x (e.symm j))

/-- The three optimization criteria of the original Config, restricted to B. -/
structure BadConfig (k : ℕ) where
  /-- The number of variables. -/
  n : ℕ
  /-- The Boolean function. -/
  f : (Fin n → ℤˣ) → ℤˣ
  /-- The chosen relevant index. -/
  i : Fin n
  /-- The degree is at most `k + 1`. -/
  deg : DegLE (toReal f) (k + 1)
  /-- `f` has `R_{k+1}` relevant variables. -/
  card_rel : (relSet f).card = R (k + 1)
  noncanonical : ¬ CanonicalOn f (k + 1)
  /-- `i` is relevant. -/
  irel : i ∈ relSet f
  /-- The influence of `i` is least within the noncanonical class. -/
  min_infl : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    Bad (k + 1) g → j ∈ relSet g →
    infl f i ≤ infl g j
  /-- `R(D_i f)` is least among those of least influence. -/
  min_relDeriv : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    Bad (k + 1) g → j ∈ relSet g →
    infl g j ≤ infl f i →
    (rel (deriv i (toReal f))).card ≤ (rel (deriv j (toReal g))).card
  /-- `c` is greatest among those of least influence and least `R(D_i f)`. -/
  max_c : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ),
    Bad (k + 1) g → j ∈ relSet g →
    infl g j ≤ infl f i → (rel (deriv j (toReal g))).card ≤ (rel (deriv i (toReal f))).card →
    eqCount (supp (deriv j (toReal g))) ≤ eqCount (supp (deriv i (toReal f)))

/-- The optimal configuration exists. -/
theorem nonempty_badConfig {k n : ℕ} (f : BooleanFunction n) (hf₀ : Bad (k + 1) f) : Nonempty (BadConfig k) := by
  classical
  let P₁ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ ((relSet g).card = R (k + 1) ∧ ¬ CanonicalOn g (k + 1)) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = m
  have h₁ : ∃ m, P₁ m := by
    obtain ⟨⟨hf, hcard⟩, hbad⟩ := hf₀
    obtain ⟨j, hj⟩ : (relSet f).Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact one_le_R (Nat.le_add_left 1 k)
    obtain ⟨z, hz⟩ := exists_infl_mul_two_pow_eq f hf j
    exact ⟨z, Fin n, inferInstance, inferInstance, f, j, hf, ⟨hcard, hbad⟩, hj, hz⟩
  let P₂ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ ((relSet g).card = R (k + 1) ∧ ¬ CanonicalOn g (k + 1)) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ ∧
      (rel (deriv j (toReal g))).card = m
  have h₂ : ∃ m, P₂ m := by
    obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz⟩ := Nat.find_spec h₁
    exact ⟨_, κ, inferInstance, inferInstance, g, j, hg, hcard, hj, hz, rfl⟩
  let P₃ : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), DegLE (toReal g) (k + 1) ∧ ((relSet g).card = R (k + 1) ∧ ¬ CanonicalOn g (k + 1)) ∧
      j ∈ relSet g ∧ infl g j * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ ∧
      (rel (deriv j (toReal g))).card = Nat.find h₂ ∧ eqCount (supp (deriv j (toReal g))) = m
  obtain ⟨m, hm⟩ : ∃ m, P₃ m := by
    obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz, hr⟩ := Nat.find_spec h₂
    exact ⟨_, κ, inferInstance, inferInstance, g, j, hg, hcard, hj, hz, hr, rfl⟩
  have hmk : m ≤ k := by
    obtain ⟨κ, _, _, g, j, hg, -, hj, -, -, rfl⟩ := hm
    exact eqCount_supp_deriv_le g hg hj
  obtain ⟨κ, _, _, g, j, hg, hcard, hj, hz, hr, hc⟩ := Nat.findGreatest_spec hmk hm
  have hmin : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → ((relSet g').card = R (k + 1) ∧ ¬ CanonicalOn g' (k + 1)) → j' ∈ relSet g' →
      infl g j ≤ infl g' j' := by
    intro κ' _ _ g' j' hg' hcard' hj'
    obtain ⟨z', hz'⟩ := exists_infl_mul_two_pow_eq g' hg' j'
    have hle : Nat.find h₁ ≤ z' :=
      Nat.find_min' h₁ ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj', hz'⟩
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (2 * (k + 1) + 1))
    rw [hz, hz']
    exact_mod_cast hle
  have hinfl : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → ((relSet g').card = R (k + 1) ∧ ¬ CanonicalOn g' (k + 1)) → j' ∈ relSet g' →
      infl g' j' ≤ infl g j → infl g' j' * 2 ^ (2 * (k + 1) + 1) = Nat.find h₁ := by
    intro κ' _ _ g' j' hg' hcard' hj' hle
    rw [le_antisymm hle (hmin g' j' hg' hcard' hj'), hz]
  have hrel : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] (g' : (κ' → ℤˣ) → ℤˣ) (j' : κ'),
      DegLE (toReal g') (k + 1) → ((relSet g').card = R (k + 1) ∧ ¬ CanonicalOn g' (k + 1)) → j' ∈ relSet g' →
      infl g' j' ≤ infl g j → Nat.find h₂ ≤ (rel (deriv j' (toReal g'))).card := by
    intro κ' _ _ g' j' hg' hcard' hj' hle
    exact Nat.find_min' h₂ ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj',
      hinfl g' j' hg' hcard' hj' hle, rfl⟩
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  refine ⟨{
    n := Fintype.card κ
    f := comap e g
    i := e j
    deg := hg.comap e
    card_rel := (card_relSet_comap e g).trans hcard.1
    noncanonical := fun hc => hcard.2 (of_comap e g hc)
    irel := mem_relSet.mpr ((isRel_comap e g j).mpr (mem_relSet.mp hj))
    min_infl := ?_
    min_relDeriv := ?_
    max_c := ?_ }⟩
  · rintro κ' _ _ g' j' ⟨⟨hg', hsize⟩, hn⟩ hj'
    have hcard' := And.intro hsize hn
    rw [infl_comap]
    exact hmin g' j' hg' hcard' hj'
  · rintro κ' _ _ g' j' ⟨⟨hg', hsize⟩, hn⟩ hj' hle
    have hcard' := And.intro hsize hn
    rw [infl_comap] at hle
    rw [card_rel_deriv_comap, hr]
    exact hrel g' j' hg' hcard' hj' hle
  · rintro κ' _ _ g' j' ⟨⟨hg', hsize⟩, hn⟩ hj' hle hle'
    have hcard' := And.intro hsize hn
    rw [infl_comap] at hle
    rw [card_rel_deriv_comap, hr] at hle'
    rw [eqCount_supp_deriv_comap, hc]
    exact Nat.le_findGreatest (eqCount_supp_deriv_le g' hg' hj')
      ⟨κ', inferInstance, inferInstance, g', j', hg', hcard', hj', hinfl g' j' hg' hcard' hj' hle,
        le_antisymm hle' (hrel g' j' hg' hcard' hj' hle), rfl⟩

/-- The first failure produces a restricted optimizer at the exact count (1). -/
theorem first_badConfig (h : ¬ UniquenessTheorem) :
    ∃ k : ℕ, 1 ≤ k ∧ (∀ j, 1 ≤ j → j ≤ k → UniqueAt j) ∧ Nonempty (BadConfig k) := by
  obtain ⟨d, hd, hn, ih⟩ := first_failure h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  unfold UniqueAt at hn
  push Not at hn
  obtain ⟨n, f, hdeg, hcount, hbad⟩ := hn
  refine ⟨k, by omega, fun j hj hjk => ih j hj (by omega), nonempty_badConfig f ?_⟩
  refine ⟨⟨(degree_le_iff f _).mp hdeg, ?_⟩, hbad⟩
  rw [← relevantSet_eq_relSet, R_eq_maxRelevant, theorem_1.2 _ (by omega)]
  exact hcount

/-- Equation (47). An equality restriction losing four derivative coordinates
cannot achieve the influence bound when comparisons are restricted to B. -/
theorem BadConfig.exclude_deficit_two {k : ℕ} (cfg : BadConfig k)
    {ι : Type} [Fintype ι] [DecidableEq ι] (u : (ι → ℤˣ) → ℤˣ)
    (hu : DegLE (toReal u) (k + 1)) {i : ι} (hi : i ∈ relSet u)
    (hloc : localDeg (toReal u) i + 2 ≤ k + 1)
    (heq : spot (k + 1) (toReal u) + 2 ^ 2 = R (k + 1))
    (hinf : infl u i ≤ 4 * infl cfg.f cfg.i)
    (hdrop : (rel (deriv i (toReal u))).card + 4 ≤
      (rel (deriv cfg.i (toReal cfg.f))).card) : False := by
  obtain ⟨-, κ, _, _, F, j, hF, hj, hinfl, hrel, -⟩ :=
    lift_bad u hu hi (t := 2) le_rfl hloc heq
  have hle : infl F j ≤ infl cfg.f cfg.i := by linarith
  have hmin := cfg.min_relDeriv F j hF hj hle
  omega

end MaximalRelevantVariables.Uniqueness

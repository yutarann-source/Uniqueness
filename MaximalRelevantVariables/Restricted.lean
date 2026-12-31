module

public import MaximalRelevantVariables.BadConfig
public import MaximalRelevantVariables.Lemma4

@[expose] public section

namespace MaximalRelevantVariables.Uniqueness

open Finset

/-- Equation (19) at a fixed degree. Used in the induction on the first failure of uniqueness. -/
def InverseAt (d : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℤˣ),
    IsMax d f → ∀ {a b : ι}, a ≠ b → ∀ ε : ℤˣ, (onlyOn f a b ε).Nonempty →
      CanonicalOn (dbl a b ε (onlyOn f a b ε) f) d → CanonicalOn f d

/-- The passage from (19) to (25), for both choices of sign. -/
def restrictedClass {d : ℕ} (h : InverseAt d) : ComparisonClass d where
  mem := Bad d
  maximal hbad := hbad.1
  closed hbad _ _ hab ε hn :=
    ⟨isMax_dbl _ hbad.1 hab ε hn, fun hc => hbad.2 (h _ hbad.1 hab ε hn hc)⟩

/-- Lemma 4 conditional on Lemma 4D. Both family comparisons are made in B.
The partition retains the labels of the original formalization. -/
theorem partition_of_inverse {d : ℕ} (hinv : InverseAt d)
    {ι : Type} [Fintype ι] [DecidableEq ι] {f₀ : (ι → ℤˣ) → ℤˣ}
    (hbad : Bad d f₀) {i₀ : ι} (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
      (P : Partition f (eqCount (supp (deriv i₀ (toReal f₀))))
        (2 ^ eqCount (supp (deriv i₀ (toReal f₀))))),
      Bad d f ∧ (∀ j, infl f (P.idx j) = infl f₀ i₀) ∧
      (∀ j, (rel (deriv (P.idx j) (toReal f))).card =
        (rel (deriv i₀ (toReal f₀))).card) ∧
      ∃ (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card ι))),
        Good (infl f₀ i₀) (rel (deriv i₀ (toReal f₀))).card
          (eqCount (supp (deriv i₀ (toReal f₀)))) f J lab ∧
        ∀ j, P.idx j ∈ J := by
  let e := Fintype.equivFin ι
  have hb : Bad d (comap e f₀) :=
    ⟨⟨hbad.1.1.comap e, (card_relSet_comap e f₀).trans hbad.1.2⟩,
      fun hc => hbad.2 (of_comap e f₀ hc)⟩
  exact lemma4_in (restrictedClass hinv) (f₀ := f₀) hb hi₀

end MaximalRelevantVariables.Uniqueness

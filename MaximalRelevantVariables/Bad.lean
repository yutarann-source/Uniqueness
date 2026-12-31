module

public import MaximalRelevantVariables.Homogeneous
public import MaximalRelevantVariables.Lemma3

@[expose] public section

namespace MaximalRelevantVariables.Uniqueness

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The same signed copy as Canonical, also for the sum types produced by lifting. -/
def CanonicalOn (f : (ι → ℤˣ) → ℤˣ) (d : ℕ) : Prop :=
  ∃ (e : (tree (d - 1)).Index ↪ ι) (σ : (tree (d - 1)).Index → ℤˣ),
    ∀ x, f x = (tree (d - 1)).eval (fun i => σ i * x (e i))

/-- The restricted comparison class B of Section 5. -/
def Bad (d : ℕ) (f : (ι → ℤˣ) → ℤˣ) : Prop := IsMax d f ∧ ¬ CanonicalOn f d

theorem canonicalOn_fin {n : ℕ} (f : BooleanFunction n) :
    CanonicalOn f d ↔ Canonical f d := Iff.rfl

theorem CanonicalOn.pure {f : (ι → ℤˣ) → ℤˣ} (hc : CanonicalOn f d) (hd : 1 ≤ d) :
    PureLevel (toReal f) d := by
  obtain ⟨e, σ, he⟩ := hc
  have hp := (tree_pure (d - 1)).rename e σ
  rw [Nat.sub_add_cancel hd] at hp
  rw [funext he]
  exact hp

/-- Corollary 3.1. The equality lift belongs to B for every deficit at least two.
In particular, the comparison in Lemma 8 retains a degree-(d-2) term. -/
theorem lift_bad (u : (ι → ℤˣ) → ℤˣ) (hu : DegLE (toReal u) d)
    {i : ι} (hi : i ∈ relSet u) {t : ℕ} (ht : 2 ≤ t)
    (hdeg : localDeg (toReal u) i + t ≤ d) (heq : spot d (toReal u) + 2 ^ t = R d) :
    localDeg (toReal u) i + t = d ∧
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : (κ → ℤˣ) → ℤˣ) (j : κ),
      Bad d F ∧ j ∈ relSet F ∧ infl F j * 2 ^ t = infl u i ∧
      (rel (deriv j (toReal F))).card ≤ (rel (deriv i (toReal u))).card + t + 1 ∧
      ∃ T, j ∈ T ∧ fourier (toReal F) T ≠ 0 ∧ T.card = d - t + t % 2 ∧
        ∃ U, i ∈ U ∧ U.card = d - t ∧ fourier (toReal F) T * 2 ^ t = fourier (toReal u) U := by
  obtain ⟨he, κ, hκ, hκ', F, j, hF, hj, hiF, hr, T, hjT, hn, hsize, hcoef⟩ :=
    lemma3_eq_tracked u hu hi (by omega : 1 ≤ t) hdeg heq
  refine ⟨he, κ, hκ, hκ', F, j, ⟨hF, ?_⟩, hj, hiF, hr, T, hjT, hn, hsize, hcoef⟩
  intro hc
  exact hn (hc.pure (by omega) T (by omega))

/-- Corollary 3.2, equations (14) and (15). -/
theorem maximizer_structure {f : (ι → ℤˣ) → ℤˣ} (hf : IsMax d f) :
    (∀ i ∈ relSet f, localDeg (toReal f) i = d) ∧
    ∀ x, f (-x) = (-1 : ℤˣ) ^ d * f x := by
  refine ⟨fun _ hi => localDeg_eq_of_maximizer hf.1 hf.2 hi, ?_⟩
  intro x
  apply sgn_injective
  have hsPow (m : ℕ) : sgn ((-1 : ℤˣ) ^ m) = sgn (-1) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, sgn_mul, ih, pow_succ]
  rw [sgn_mul, hsPow, sgn_pow]
  change toReal f (-x) = _ * toReal f x
  rw [fourier_expansion (toReal f) (-x), fourier_expansion (toReal f) x, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : fourier (toReal f) S = 0
  · simp [hs]
  have hp := parity_of_maximizer hf.1 hf.2 hs
  have hchi : chi S (-x) = sgn (-1) ^ S.card * chi S x := by
    rw [chi, chi]
    simp only [Pi.neg_apply, sgn_neg, prod_neg, sgn_one]
  rw [hchi, sgn_pow, hp]
  ring

end MaximalRelevantVariables.Uniqueness

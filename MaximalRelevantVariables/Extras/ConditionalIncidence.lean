module
public import Solution
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open MaximalRelevantVariables.Sec6
variable {k : ℕ} {cfg : BadConfig k} {κ : Type} [Fintype κ] [DecidableEq κ]
  {g : (κ → ℤˣ) → ℤˣ} {j : κ}

/-- Equation (37). The empty Walsh coefficient is the uniform mean.
No intersection or positive codimension hypothesis is required. -/
theorem conditional_incidence (hg : Comparison.IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {y : κ} (hy : y ∈ relSet g)
    (hyj : y ∉ rel (deriv j (toReal g))) {B : Finset (κ → ℤˣ)} (hB : IsFlat B)
    (hjB : j ∉ eqIdx B) (hyB : y ∉ eqIdx B) (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0)
    : let A := hull (supp (deriv j (toReal g)))
      let I := ind (deriv j (toReal g))
      fourier (fun x => I x * indS B x) ∅ =
        fourier I ∅ * (fourier (fun x => indS A x * indS B x) ∅ / fourier (indS A) ∅) := by
  dsimp only
  have hXne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  have hAflat := isFlat_hull hXne
  set A := hull (supp (deriv j (toReal g))) with hA
  set φ := ind (deriv j (toReal g)) with hφ
  obtain ⟨x₁, hx₁⟩ := hXne
  have hα0 := Comparison.fourier_indS_empty_pos hAflat.1
  have hindA : ind (indS A) = indS A := funext fun x => by
    by_cases hx : x ∈ A <;> simp [ind, indS, hx]
  have hkey : ∀ S, fourier φ S * fourier (indS B) S =
      (fourier φ ∅ / fourier (indS A) ∅) * (fourier (indS A) S * fourier (indS B) S) := by
    intro S
    by_cases hSA : ConstOn S A
    · have h1 := fourier_ind_symmDiff (deriv j (toReal g)) S ∅ (chi S x₁) fun x hx =>
        hSA x (subset_hull _ (mem_supp.mpr hx)) x₁ (subset_hull _ hx₁)
      have h2 := fourier_ind_symmDiff (indS A) S ∅ (chi S x₁) fun x hx =>
        hSA x (by by_contra h; simp [indS, h] at hx) x₁ (subset_hull _ hx₁)
      rw [Comparison.symmDiff_empty'] at h1 h2
      rw [hindA] at h2
      rw [hφ, h1, h2]
      field_simp
    · rw [Comparison.fourier_indS_of_not_constOn hAflat hSA, zero_mul, mul_zero]
      by_cases hSB : ConstOn S B
      · rw [hφ, Comparison.fourier_ind_eq_zero S.card g j y B S rfl hg heq hy hyj hB hjB hyB hvan hSB hSA,
          zero_mul]
      · rw [Comparison.fourier_indS_of_not_constOn hB hSB, mul_zero]
  have h := sum_mul_eq φ (indS B)
  have h' := sum_mul_eq (indS A) (indS B)
  rw [sum_congr rfl fun S _ => hkey S, ← mul_sum] at h
  rw [mul_left_comm,← h'] at h
  change fourier (fun x => φ x * indS B x) ∅ =
    fourier φ ∅ * (fourier (fun x => indS A x * indS B x) ∅ / fourier (indS A) ∅)
  simp only [fourier,chi_empty,mul_one]
  unfold fourier at h
  simp only [chi_empty,mul_one] at h
  rw [h]
  ring

end MaximalRelevantVariables.Uniqueness


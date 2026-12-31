module
public import Solution

@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lemma 5D. No ternary range hypothesis. -/
theorem integer_energy_grid {P : (ι → ℤˣ) → ℝ} {s : ℕ}
    (hi : IsIntValued P) (hd : DegLE P s) (hs : 1 ≤ s) :
    (∀ S, ∃ z : ℤ, (2:ℝ)^s * fourier P S = z) ∧
    ∃ z : ℤ, (2:ℝ)^(s-1) * (2^s * ((∑ x, P x ^ 2) / 2^Fintype.card ι)) = z := by
  refine ⟨fourier_int hi hd, ?_⟩
  obtain ⟨z,hz⟩ := sum_sq_fourier_int_even hi hd hs
  refine ⟨z, ?_⟩
  rw [sum_sq_eq, mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [mul_pow] at hz
  rw [← mul_sum] at hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  simp only [Nat.succ_sub_one, pow_succ] at hz ⊢
  linarith

def sensAt (f : (ι → ℤˣ) → ℤˣ) (x : ι → ℤˣ) : ℕ :=
  (univ.filter fun i => f (flip i x) ≠ f x).card

def cubeLap (P : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) : ℝ :=
  ∑ i, (P x - P (flip i x)) / 2

theorem cubeLap_chi (S : Finset ι) (x : ι → ℤˣ) :
    cubeLap (chi S) x = S.card * chi S x := by
  unfold cubeLap
  calc
    _ = ∑ i : ι, if i ∈ S then chi S x else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ S
      · rw [chi_flip_of_mem h, ite_eq_left h]; ring
      · rw [chi_flip_of_notMem h, ite_eq_right h]; ring
    _ = _ := by simp

theorem cubeLap_boolean (f : (ι → ℤˣ) → ℤˣ) (x : ι → ℤˣ) :
    cubeLap (toReal f) x = sensAt f x * toReal f x := by
  unfold cubeLap sensAt
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : f (flip i x) = f x
  · simp [toReal,h]
  · rw [ite_eq_left h]
    unfold toReal
    rw [sgn_eq_neg_of_ne (Ne.symm h)]
    ring

theorem cubeLap_spectral (P : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :
    cubeLap P x = ∑ S : Finset ι, (S.card : ℝ) * fourier P S * chi S x := by
  unfold cubeLap
  conv_lhs =>
    arg 2
    ext i
    rw [fourier_expansion P x, fourier_expansion P (flip i x), ← sum_sub_distrib, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [mul_comm (S.card : ℝ), mul_assoc, ← cubeLap_chi]
  unfold cubeLap
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem pure_iff_sensitivity (f : (ι → ℤˣ) → ℤˣ) (d : ℕ) :
    PureLevel (toReal f) d ↔ ∀ x, sensAt f x = d := by
  constructor
  · intro h x
    have e : (sensAt f x : ℝ) * toReal f x = d * toReal f x := by
      rw [← cubeLap_boolean, cubeLap_spectral]
      conv_rhs => rw [fourier_expansion (toReal f) x, mul_sum]
      apply sum_congr rfl
      intro S _
      by_cases he : S.card = d
      · rw [he,mul_assoc]
      · simp [h S he]
    exact_mod_cast mul_right_cancel₀ (show toReal f x ≠ 0 from sgn_ne_zero _) e
  · intro h S hs
    have he := fourier_of_eq_sum (φ := fun x => (d:ℝ) * toReal f x)
      (c := fun T => (T.card : ℝ) * fourier (toReal f) T)
      (fun x => by rw [← cubeLap_spectral, cubeLap_boolean,h]) S
    rw [fourier_const_mul] at he
    exact (mul_eq_mul_right_iff.mp he).resolve_left (by exact_mod_cast Ne.symm hs)

/-- Corollary 23.2 in arbitrary ambient dimension. -/
theorem extremizer_level {n d : ℕ} (f : BooleanFunction n) (hd : 1 ≤ d)
    (hdeg : degree f ≤ d) (hc : (relevantSet f).card = 3*2^(d-1)-2) :
    PureLevel (toReal f) d ∧ degree f = d ∧ ∀ x, sensAt f x = d := by
  have H := uniqueness d hd f hdeg hc
  exact ⟨H.pure hd, H.exact_degree hd, (pure_iff_sensitivity f d).mp (H.pure hd)⟩

end MaximalRelevantVariables.Uniqueness

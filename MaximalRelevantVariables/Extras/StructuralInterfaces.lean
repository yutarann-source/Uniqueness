module
public import Solution
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset

/-- Lemma 4B. Integer comparisons include q = -1, when D vanishes. -/
theorem diagonal_coefficients {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B C D : (ι → ℤˣ) → ℝ) (ε : ℝ) (hε : ε ^ 2 = 1)
    (q : ℤ) (_hq : -1 ≤ q)
    (ha : ∀ S : Finset ι, (S.card : ℤ) ≠ q+2 → fourier A S = 0)
    (hd : ∀ S : Finset ι, q < (S.card : ℤ) → fourier D S = 0)
    (hz : ∀ x, ∀ b : ℝ, b ^ 2 = 1 →
      A x + ε * b * B x + b * C x + ε * b * b * D x = 0) :
    A = 0 ∧ D = 0 ∧ C = (fun x => -ε * B x) ∧
    ∀ x, ∀ a b : ℝ, A x + a * B x + b * C x + a * b * D x = (a - ε * b) * B x := by
  have he : A = fun x => -ε * D x := by
    funext x
    linarith [hz x 1 (by norm_num),hz x (-1) (by norm_num)]
  have hA : A = 0 := by
    funext x
    apply eq_zero_of_fourier_eq_zero
    intro S
    by_cases h : (S.card : ℤ) = q+2
    · rw [he,fourier_const_mul,hd S (by omega),mul_zero]
    · exact ha S h
  have hD : D = 0 := by
    have hn : ε ≠ 0 := by intro h;norm_num [h] at hε
    funext x
    exact (mul_eq_zero.mp (congrFun (he.symm.trans hA) x)).resolve_left (neg_ne_zero.mpr hn)
  have hC : C = fun x => -ε * B x := by
    funext x
    linarith [hz x 1 (by norm_num),hz x (-1) (by norm_num)]
  refine ⟨hA,hD,hC,fun x a b => ?_⟩
  simp only [hA,hD,hC,Pi.zero_apply]
  ring

theorem replacement_witness {n d e : ℕ} {u v : BooleanFunction n}
    (hu : Canonical u e) (hv : Canonical v e) (hs : relSet u = relSet v)
    (C : Cube n → ℤˣ → ℤˣ)
    (hout : ∀ x y, (∀ i ∉ relSet u, x i = y i) → ∀ z, C x z = C y z)
    (hc : Canonical (fun x => C x (u x)) d) :
    Canonical (fun x => C x (v x)) d ∧
    ∃ (p : Fin n ≃ Fin n) (s : Fin n → ℤˣ),
      (∀ i ∉ relSet u, p i = i ∧ s i = 1) ∧
      (∀ i, p i ∈ relSet u ↔ i ∈ relSet u) ∧
      ∀ x : Cube n, let y := fun i => s i * x (p i)
                    u y = v x ∧ C y (u y) = C x (v x) := by
  obtain ⟨p,s,he,ho⟩ := local_change hu hv hs
  refine ⟨replace_subtree hu hv hs C hout hc,p,s,ho,?_,?_⟩
  · intro i
    constructor
    · intro hi
      by_contra hn
      rw [(ho i hn).1] at hi
      exact hn hi
    · intro hi
      by_contra hn
      exact hn ((p.injective (ho (p i) hn).1).symm ▸ hi)
  · intro x
    dsimp only
    rw [he]
    exact ⟨rfl,hout _ _ (fun i hi => by rw [(ho i hi).1,(ho i hi).2,one_mul]) _⟩

end MaximalRelevantVariables.Uniqueness

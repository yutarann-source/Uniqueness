module

public import MaximalRelevantVariables.Grafting

public section

namespace MaximalRelevantVariables.Uniqueness

open Finset
variable {n d e : ℕ} {u v : BooleanFunction n}

/-- Two canonical functions on the same relevant coordinates are related by a
signed permutation fixing every outside coordinate. -/
theorem local_change (hu : Canonical u e) (hv : Canonical v e) (hs : relSet u = relSet v) :
    ∃ (p : Fin n ≃ Fin n) (s : Fin n → ℤˣ),
      (∀ x : Cube n, u (fun i => s i * x (p i)) = v x) ∧
      ∀ i ∉ relSet u, p i = i ∧ s i = 1 := by
  classical
  obtain ⟨l, σ, hl⟩ := hu
  obtain ⟨r, τ, hr⟩ := hv
  let p := Function.extend l r id
  let s := Function.extend l (fun i => (σ i)⁻¹ * τ i) (fun _ => (1 : ℤˣ))
  have hp (i) : p (l i) = r i := l.injective.extend_apply _ _ _
  have hσ (i) : s (l i) = (σ i)⁻¹ * τ i := l.injective.extend_apply _ _ _
  have outside : ∀ i ∉ relSet u, p i = i ∧ s i = 1 := by
    intro i hi
    have hn : ¬ ∃ j, l j = i := by
      rintro ⟨j, rfl⟩
      exact hi (by rw [signed_support u l σ hl]; simp)
    simp [p, s, hn]
  have onto : Function.Surjective p := by
    intro i
    by_cases hi : i ∈ relSet u
    · rw [hs, signed_support v r τ hr, mem_map] at hi
      obtain ⟨j, _, rfl⟩ := hi
      exact ⟨l j, hp j⟩
    · exact ⟨i, (outside i hi).1⟩
  refine ⟨Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr onto, onto⟩, s, ?_, outside⟩
  intro x
  change u (fun i => s i * x (p i)) = v x
  rw [hl, hr]
  congr 1
  funext i
  rw [hp, hσ, ← mul_assoc, mul_inv_cancel_left]

/-- Lemma 4D, nonroot substitution after the factorization f = H + QW.
The context may be any function of the outside inputs and the subtree value. -/
theorem replace_subtree (hu : Canonical u e) (hv : Canonical v e)
    (hs : relSet u = relSet v) (C : Cube n → ℤˣ → ℤˣ)
    (hout : ∀ x y, (∀ i ∉ relSet u, x i = y i) → ∀ z, C x z = C y z)
    (hc : Canonical (fun x => C x (u x)) d) :
    Canonical (fun x => C x (v x)) d := by
  obtain ⟨p, s, he, ho⟩ := local_change hu hv hs
  obtain ⟨l, σ, hl⟩ := hc
  refine ⟨l.trans p.toEmbedding, fun i => σ i * s (l i), ?_⟩
  intro x
  let y : Cube n := fun i => s i * x (p i)
  have hy : ∀ i ∉ relSet u, x i = y i := by
    intro i hi
    obtain ⟨h1, h2⟩ := ho i hi
    simp [y, h1, h2]
  change C x (v x) = _
  rw [hout x y hy, ← he x]
  exact (hl y).trans (by simp [y, mul_assoc])

end MaximalRelevantVariables.Uniqueness

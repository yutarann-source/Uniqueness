module
public import Solution
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open MaximalRelevantVariables.L8
variable {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ}
  {c m : ℕ} {L : Type*} {lab : κ → L} {P : Partition f c m}

lemma outside_incidence (h : Labelled P lab) {y : κ} (hy : (Iset P y).Nonempty)
    (hz : y ∉ P.Z) (j : Fin m) :
    j ∈ Iset P y ↔ ∃ x ∈ P.A j, flip y x ∈ P.A j ∧ f (flip y x) ≠ f x := by
  have hf (x : κ → ℤˣ) : flip y x ∈ P.A j ↔ x ∈ P.A j := by
    have hh := flip_mem_hull_iff (P.flat j).1
      (show y ∉ eqIdx (P.A j) from fun he => hz (mem_biUnion.mpr ⟨j,mem_univ _,he⟩)) (x := x)
    rwa [(P.flat j).2] at hh
  constructor
  · intro hj
    have hr := (mem_Iset P).mp hj
    have hn : y ≠ P.idx j := fun he => idx_notMem_rel P j (he ▸ hr)
    obtain ⟨x,hx⟩ := mem_rel.mp hr
    have hm (v : ℤˣ) : Function.update x (P.idx j) v ∈ P.A j := by
      by_contra he
      apply hx
      have h1 := deriv_eq_zero_of_notMem P j he
      have h2 := deriv_eq_zero_of_notMem P j ((hf _).not.mpr he)
      rw [← Sec6.update_flip_comm hn] at h2
      simp only [deriv,Function.update_idem] at h1 h2
      exact h2.trans h1.symm
    by_contra he
    have hsame (v : ℤˣ) : f (flip y (Function.update x (P.idx j) v)) =
        f (Function.update x (P.idx j) v) := by
      by_contra hne
      exact he ⟨_,hm v,(hf _).mpr (hm v),hne⟩
    exact hx (by simp only [deriv,toReal,Sec6.update_flip_comm hn,hsame])
  · rintro ⟨x,hx,_,hne⟩
    obtain ⟨i,hi⟩ := hy
    obtain ⟨l,hl,hxl⟩ := P.exists_of_deriv_ne_zero h.hconst
      ((Sec6.deriv_ne_zero_iff_flip f y x).mpr hne) ⟨i,(mem_Iset P).mp hi⟩
    rw [eq_of_mem_A P hx hxl]
    exact (mem_Iset P).mpr hl

/-- Lemma 7. The right sides of the equations are signs read at one witness. -/
theorem affine_binders (h : Labelled P lab) {y : κ} (hy : (Iset P y).Nonempty) :
    (∃ z, P.bind y z = 1 ∧ ∀ x, P.bind y x = 1 ↔
      ∀ S, fourier (P.bind y) S ≠ 0 → chi S x = chi S z ∧ (chi S z = 1 ∨ chi S z = -1)) ∧
    (∀ x, P.bind y (flip y x) = P.bind y x) ∧
    (∀ x, deriv y (toReal f) x ≠ 0 → P.bind y x = 1) ∧
    (y ∉ P.Z → ∀ j, j ∈ Iset P y ↔ ∃ x ∈ P.A j, flip y x ∈ P.A j ∧ f (flip y x) ≠ f x) := by
  obtain ⟨j,hj⟩ := hy
  obtain ⟨z,hz⟩ := A_nonempty P j
  have hr := (mem_Iset P).mp hj
  have hb := bind_eq_one P hr hz
  refine ⟨⟨z,hb,?_⟩,bind_flip_self P y,?_,fun hz' => outside_incidence h ⟨j,hj⟩ hz'⟩
  · intro x
    constructor
    · intro hx S hs
      obtain ⟨σ,he,_⟩ := h.hconst y S hs
      exact ⟨(he x (by rw [hx];exact one_ne_zero)).trans (he z (by rw [hb];exact one_ne_zero)).symm,
        eq_one_or_eq_neg_one_of_sq_eq_one (by rw [sq,chi_mul_self])⟩
    · intro he
      rw [← hb,fourier_expansion (P.bind y) x,fourier_expansion (P.bind y) z]
      refine sum_congr rfl fun S _ => ?_
      by_cases hs : fourier (P.bind y) S = 0
      · simp [hs]
      · rw [(he S hs).1]
  · intro x hx
    obtain ⟨l,hl,hxl⟩ := P.exists_of_deriv_ne_zero h.hconst hx ⟨j,hr⟩
    exact bind_eq_one P hl hxl

end MaximalRelevantVariables.Uniqueness


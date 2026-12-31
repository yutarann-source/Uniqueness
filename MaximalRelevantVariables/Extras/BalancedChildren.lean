module
public import RootSets
public import Root
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {n k : ℕ} {u v : BooleanFunction n}

theorem canonical_balanced (hu : Canonical u (k+1)) :
    fourier (toReal u) ∅ = 0 := hu.pure (by omega) ∅ (by simp)

theorem disjoint_independent (hd : Disjoint (relSet u) (relSet v)) (F G : ℤˣ → ℝ) :
    fourier (fun x => F (u x) * G (v x)) ∅ =
    fourier (fun x => F (u x)) ∅ * fourier (fun x => G (v x)) ∅ := by
  have dep (w : BooleanFunction n) (x y : Cube n)
      (h : ∀ i ∈ relSet w, x i = y i) : w x = w y := by
    apply sgn_injective
    apply dependsOn_rel (toReal w)
    rwa [rel_toReal]
  have h1 : ∀ x y, (∀ i ∈ relSet u, x i = y i) → F (u x) = F (u y) :=
    fun x y h => congrArg F (dep u x y h)
  have h2 : ∀ x y, (∀ i ∉ relSet u, x i = y i) → G (v x) = G (v y) :=
    fun x y h => congrArg G (dep v x y fun i hi => h i (disjoint_left.mp hd.symm hi))
  simpa using fourier_mul_of_dependsOn (φ := fun x => F (u x)) (ψ := fun x => G (v x))
    h1 h2 ∅

theorem canonical_orthogonal (hu : Canonical u (k+1)) (hd : Disjoint (relSet u) (relSet v)) :
    fourier (fun x => toReal u x * toReal v x) ∅ = 0 := by
  change fourier (fun x => sgn (u x) * sgn (v x)) ∅ = 0
  rw [disjoint_independent hd sgn sgn]
  exact mul_eq_zero_of_left (canonical_balanced hu) _

theorem root_unique_iff (hf : Canonical u (k+2)) (h : relSet u = univ) :
    (∃! A, HasRoot k u A) ↔ 3 ≤ k+2 := by
  have he := root_count hf h
  rw [← show (univ.filter (HasRoot k u)).card = 1 ↔ ∃! A, HasRoot k u A by
    rw [card_eq_one]
    constructor
    · rintro ⟨A,hA⟩
      have hh (B) : HasRoot k u B ↔ B = A := by
        simpa using (show B ∈ univ.filter (HasRoot k u) ↔ B ∈ ({A} : Finset _) by rw [hA])
      exact ⟨A,(hh A).mpr rfl,fun B => (hh B).mp⟩
    · rintro ⟨A,ha,hh⟩
      refine ⟨A,?_⟩
      ext B
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨hh B,fun e => e.symm ▸ ha⟩]
  rw [he]
  split <;> omega

end MaximalRelevantVariables.Uniqueness

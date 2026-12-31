module
public import MaximalRelevantVariables.FirstPartition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]

/-- Diagonal entries of the reverse matrix product, equation (29). -/
theorem row_identity (a : J → ι → ℝ) (n : ι → ℕ)
    (hc : Fintype.card ι = Fintype.card J)
    (hn : ∀ i, 0 < n i)
    (orth : ∀ i l, (∑ j, a j i * a j l) = if i = l then (n i : ℝ) else 0)
    (j : J) : ∑ i, a j i ^ 2 / (n i : ℝ) = 1 := by
  let A : Matrix J ι ℝ := Matrix.of a
  let B : Matrix ι J ℝ := Matrix.of fun i j => a j i / (n i : ℝ)
  have he : B * A = 1 := by
    ext i l
    simp only [Matrix.mul_apply,B,A,Matrix.of_apply,div_mul_eq_mul_div,← sum_div,orth,
      Matrix.one_apply]
    by_cases h : i = l
    · have hp : (n i : ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
      simp [h, show (n l : ℝ) ≠ 0 from h ▸ hp]
    · simp [h]
  have rev := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mp he
  have hd := congrArg (fun M : Matrix J J ℝ => M j j) rev
  simpa only [Matrix.mul_apply,Matrix.one_apply_eq,A,B,Matrix.of_apply,
    ← mul_div_assoc,sq] using hd

/-- A square orthogonal system of signed incidence columns, including the
constant column z. Every row meets a second column with full support. -/
theorem column_at_row (a : J → ι → ℝ) (z : ι) (k : ℕ)
    (hc : Fintype.card ι = Fintype.card J) (hm : Fintype.card J = 2^(k+1))
    (hz : ∀ j, a j z = 1) (hs : ∀ j i, a j i ≠ 0 → a j i ^ 2 = 1)
    (hn : ∀ i, ∃ j, a j i ≠ 0)
    (ho : ∀ i l, i ≠ l → ∑ j, a j i * a j l = 0)
    (j : J) : ∃ i, i ≠ z ∧ ∀ u, a u i ≠ 0 := by
  let S (i : ι) := univ.filter (fun u => a u i ≠ 0)
  let n (i : ι) := (S i).card
  have hpos (i) : 0 < n i := by
    obtain ⟨u,hu⟩ := hn i
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have horth (i l) : (∑ u, a u i * a u l) = if i = l then (n i : ℝ) else 0 := by
    by_cases h : i = l
    · subst l
      rw [ite_eq_left rfl]
      have he (u) : a u i * a u i = if a u i ≠ 0 then (1:ℝ) else 0 := by
        by_cases hu : a u i = 0
        · simp [hu]
        · rw [← sq, hs u i hu, ite_eq_left hu]
      simp_rw [he]
      rw [← sum_filter]
      simp [n,S]
    · rw [ho i l h,ite_eq_right h]
  have hr := row_identity a n hc hpos horth j
  have nz : n z = 2^(k+1) := by simp [n,S,hz,hm]
  let R := (univ.erase z).filter (fun i => a j i ≠ 0)
  have eq : 1 / (2:ℝ)^(k+1) + (∑ i ∈ R, 1 / (n i : ℝ)) = 1 := by
    refine Eq.trans ?_ hr
    rw [← add_sum_erase _ _ (mem_univ z), hz, one_pow, nz]
    push_cast
    congr 1
    unfold R
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : a j i = 0
    · simp [h]
    · rw [ite_eq_left h, hs j i h]
  obtain ⟨i,hi,he⟩ := full_column R n (fun i _ => hpos i)
    (fun i _ => (card_le_univ (S i)).trans_eq hm) eq
  have hall : S i = univ := eq_univ_of_card (S i) (he.trans hm.symm)
  exact ⟨i,(mem_erase.mp (mem_filter.mp hi).1).1,fun u =>
    (mem_filter.mp (show u ∈ S i by rw [hall]; exact mem_univ _)).2⟩

end MaximalRelevantVariables.Uniqueness
open MaximalRelevantVariables.Uniqueness
#print axioms row_identity
#print axioms column_at_row

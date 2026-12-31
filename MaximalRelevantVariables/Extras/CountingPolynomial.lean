module
public import Enumeration
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset Polynomial
open scoped Classical

theorem top_count_pos {d : ℕ} (hd : 1 ≤ d) : 0 < countA d (R d) := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  have hr := exact_size (k+1) hd
  rw [Nat.add_sub_cancel] at hr
  have he : Fintype.card (tree k).Index = R (k+1) := by have := tree_size k; omega
  let e := Fintype.equivFinOfCardEq he
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨⟨comap e (tree k).eval,(tree_degree_bound k).comap e⟩,?_⟩⟩
  apply eq_univ_of_card
  change (relSet (comap e (tree k).eval)).card = _
  rw [card_relSet_comap,tree_count,Fintype.card_fin]
  omega

def countTerm (d j : ℕ) : ℚ[X] :=
  C ((countA d j : ℚ) / j.factorial) * descPochhammer ℚ j

def countPolynomial (d : ℕ) : ℚ[X] :=
  ∑ j ∈ range (R d + 1), countTerm d j

theorem eval_count (d n : ℕ) : (countPolynomial d).eval (n:ℚ) = (countB d n : ℚ) := by
  rw [exact_count,countPolynomial,eval_finsetSum,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [countTerm,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hp : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem degree_count {d : ℕ} (hd : 1 ≤ d) :
    (countPolynomial d).natDegree = R d ∧
    (countPolynomial d).leadingCoeff = (countA d (R d) : ℚ) / (R d).factorial := by
  have hpos := top_count_pos hd
  have hr : 0 < R d := by
    have := exact_size d hd
    have : 0 < (2:ℕ)^(d-1) := by positivity
    omega
  have htop : (countTerm d (R d)).natDegree = R d := by
    rw [countTerm,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by positivity)),
      descPochhammer_natDegree]
  have hlow : (∑ j ∈ range (R d), countTerm d j).natDegree < (countTerm d (R d)).natDegree := by
    rw [htop]
    apply lt_of_le_of_lt (b := R d - 1) _ (by omega)
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [countTerm]
    apply natDegree_mul_le.trans
    rw [natDegree_C,descPochhammer_natDegree]
    have := mem_range.mp hj
    omega
  rw [countPolynomial,sum_range_succ,natDegree_add_eq_right_of_natDegree_lt hlow,htop,
    leadingCoeff_add_of_degree_lt (degree_lt_degree hlow)]
  simp [countTerm,leadingCoeff_mul,(monic_descPochhammer ℚ (R d)).leadingCoeff]

theorem parity_count {d n : ℕ} (h : d+1 ≤ n) :
    Fintype.card {f : BooleanFunction n // ∀ S : Finset (Fin n),
      S.card ≤ n-d-1 → fourier (toReal f) S = 0} =
      ∑ j ∈ range (R d+1), countA d j * n.choose j := by
  rw [← exact_count]
  have he := Fintype.card_congr (parityEquiv (ι := Fin n) d (by simpa using h))
  simpa [countB,BoundedCube] using he.symm

end MaximalRelevantVariables.Uniqueness
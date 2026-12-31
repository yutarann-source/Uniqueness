module
public import Labeled
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset Polynomial Filter Asymptotics
open scoped Classical

def coeffMain (k : ℕ) : ℚ := 2 / 2^(2^k)

theorem leading_explicit (k : ℕ) :
    (countPolynomial (k+2)).leadingCoeff = coeffMain k := by
  rw [(degree_count (d := k+2) (by omega)).2,coeffMain,
    div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast labeled_formula k

theorem first_coefficients :
    (countPolynomial 1).leadingCoeff = 2 ∧
    (countPolynomial 2).leadingCoeff = 1 ∧
    (countPolynomial 3).leadingCoeff = 1/2 ∧
    (countPolynomial 4).leadingCoeff = 1/8 ∧
    (countPolynomial 5).leadingCoeff = 1/128 ∧
    (countPolynomial 6).leadingCoeff = 1/32768 := by
  have hr : R 1 = 1 := by have := exact_size 1 le_rfl; norm_num at this; omega
  rw [(degree_count (d := 1) le_rfl).2,hr,count_one,leading_explicit 0,
    leading_explicit 1,leading_explicit 2,leading_explicit 3,leading_explicit 4]
  norm_num [coeffMain]

def natPower (k : ℕ) (n : ℕ) : ℝ := (n:ℝ)^k

theorem natPower_le {i j : ℕ} (h : i ≤ j) : natPower i =O[atTop] natPower j := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [natPower,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^i),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^j),one_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast hn) h

theorem partial_poly_bound (p : ℚ[X]) {m j : ℕ} (h : m ≤ j+1) :
    (fun n : ℕ => ∑ i ∈ range m, (p.coeff i : ℝ) * natPower i n) =O[atTop] natPower j := by
  have hh : (∑ i ∈ range m, fun n : ℕ => (p.coeff i : ℝ) * natPower i n) =O[atTop] natPower j := by
    apply IsBigO.sum
    intro i hi
    have := mem_range.mp hi
    exact (natPower_le (i := i) (j := j) (by omega)).const_mul_left _
  refine hh.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  exact Finset.sum_apply _ _ _

theorem eval_real (p : ℚ[X]) (n : ℕ) :
    ((p.eval (n:ℚ) : ℚ) : ℝ) = ∑ i ∈ range (p.natDegree+1), (p.coeff i : ℝ) * natPower i n := by
  rw [eval_eq_sum_range]
  unfold natPower
  push_cast
  rfl

theorem count_upper {d m : ℕ} (hd : 1 ≤ d) (hm : R d ≤ m) :
    (fun n => (countB d n : ℝ)) =O[atTop] natPower m := by
  refine (partial_poly_bound (countPolynomial d)
    (m := (countPolynomial d).natDegree+1) (j := m)
    (by rw [(degree_count hd).1];omega)).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [← eval_real,eval_count]
  push_cast
  rfl

theorem count_asymptotic (k : ℕ) :
    (fun n => (countB (k+2) n : ℝ) - (coeffMain k : ℝ) * natPower (R (k+2)) n)
      =O[atTop] natPower (R (k+2)-1) := by
  let p := countPolynomial (k+2)
  have he : p.natDegree = R (k+2) := (degree_count (by omega)).1
  refine (partial_poly_bound p (m := p.natDegree) (j := R (k+2)-1)
    (by omega)).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  have e := eval_real p n
  rw [sum_range_succ,show p.coeff p.natDegree = coeffMain k from leading_explicit k,
    he] at e
  unfold p at e
  rw [eval_count] at e
  push_cast at e
  rw [he]
  exact eq_sub_iff_add_eq.mpr e.symm

end MaximalRelevantVariables.Uniqueness

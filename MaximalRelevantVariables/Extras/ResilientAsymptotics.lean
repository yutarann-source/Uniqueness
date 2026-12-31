module
public import Leading
public import Resilience
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset Polynomial Filter Asymptotics
open scoped Classical

def leadingTerm (k n : ℕ) := (coeffMain k : ℝ) * natPower (R (k+2)) n

theorem resilience_polynomial (k : ℕ) :
    (countPolynomial (k+2)).natDegree = R (k+2) ∧
    ∀ n : ℕ, k+3 ≤ n →
      (countPolynomial (k+2)).eval (n:ℚ) = (resilientCount n (n-(k+3)) : ℚ) :=
  ⟨(degree_count (by omega)).1,fun n h => by rw [resilience_at_least h,eval_count]⟩

theorem resilience_asymptotic (k : ℕ) :
    (fun n => (resilientCount n (n-(k+3)) : ℝ) - leadingTerm k n)
      =O[atTop] natPower (R (k+2)-1) := by
  refine (count_asymptotic k).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (k+3)] with n hn
  rw [resilience_at_least hn]
  rfl

theorem resilience_exact_asymptotic (k : ℕ) :
    (fun n => (exactResCount n (n-(k+3)) : ℝ) - leadingTerm k n)
      =O[atTop] natPower (R (k+2)-1) := by
  have hh := count_upper (d := k+1) (m := R (k+2)-1) (by omega) (by rw [size_succ];omega)
  refine ((count_asymptotic k).sub hh).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (k+3)] with n hn
  rw [resilience_exact (k := k+1) hn,Nat.cast_sub (count_mono _ _)]
  unfold leadingTerm
  ring

theorem immune_asymptotic (k : ℕ) :
    (fun n => (immuneCount n (n-(k+3)) : ℝ) - leadingTerm k n)
      =O[atTop] natPower (R (k+2)-1) := by
  have hh := (natPower_le (Nat.zero_le (R (k+2)-1))).const_mul_left (2:ℝ)
  refine ((count_asymptotic k).add hh).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (3*(k+2))] with n hn
  rw [immune_at_least hn]
  simp only [leadingTerm,natPower,pow_zero,mul_one,Nat.cast_add,Nat.cast_ofNat]
  ring

end MaximalRelevantVariables.Uniqueness

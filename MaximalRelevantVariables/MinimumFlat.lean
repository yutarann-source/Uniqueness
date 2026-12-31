module
public import MaximalRelevantVariables.Rows
public import MaximalRelevantVariables.Lemma8
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {f : (ι → ℤˣ) → ℤˣ}

/-- The minimum-energy branch of the gap theorem is a signed-equation cell.
The block argument is adapted from Section6. -/
theorem minimum_flat (hf : IsMax (k+1) f) {i : ι} (hi : i ∈ relSet f)
    (low : 2 * (2:ℝ)^k * infl f i < 3) :
    IsFlat (supp (deriv i (toReal f))) ∧ eqCount (supp (deriv i (toReal f))) = k := by
  let φ := deriv i (toReal f)
  let Bset := supp φ
  have hd : DegLE φ k := hf.1.deriv i
  obtain ⟨a₁,ha₁⟩ := (isRel_iff_exists_deriv _ _).mp (mem_relSet.mp hi)
  have ha₁B : a₁ ∈ Bset := mem_supp.mpr ha₁
  have hmin : 2^k * Bset.card = 2^Fintype.card ι := by
    rcases energy_gap (isTernary_deriv_toReal f i).isIntValued hd ha₁ with he | he
    · change 2^k * (∑ x, deriv i (toReal f) x ^ 2) = _ at he
      rw [sum_sq_deriv_toReal_eq_card] at he
      unfold Bset φ supp
      exact_mod_cast he
    · rw [infl_eq_sum, ← mul_div_assoc,div_lt_iff₀ (by positivity)] at low
      linarith
  have hpar (x : ι → ℤˣ) : φ (fun j => -x j) ≠ 0 ↔ φ x ≠ 0 := by
    unfold φ
    rw [L8.deriv_neg_of_max hf.1 hf.2]
    exact ⟨right_ne_zero_of_mul, fun hx => mul_ne_zero (pow_ne_zero _ (by norm_num)) hx⟩
  let : Nonempty ι := ⟨i⟩
  obtain ⟨c,Bs,ε,rp,C,hC,_,_,_,hφ⟩ := minSupport_structure_of_parity hd hmin hpar
  have hmemB : ∀ a, a ∈ Bset ↔ InBlockFlat ∅ c Bs ε a := by
    intro a
    change a ∈ supp φ ↔ _
    rw [mem_supp, hφ a]
    
    constructor
    · intro h
      by_contra h'
      rw [ite_eq_right h'] at h
      exact h rfl
    · intro h
      rw [ite_eq_left h]
      exact mul_ne_zero hC (prod_ne_zero_iff.mpr fun B _ => pow_ne_zero _ (sgn_ne_zero _))
  have hBflat : IsFlat Bset := by
    refine ⟨⟨a₁, ha₁B⟩, Subset.antisymm (fun z hz => ?_) (subset_hull _)⟩
    rw [hmemB]
    refine ⟨fun l hl => absurd hl (notMem_empty l), fun B hB l hl l' hl' => ?_⟩
    have hlink : Linked Bset l l' := by
      intro x hx x' hx'
      have h1 := ((hmemB x).mp hx).2 B hB l hl l' hl'
      have h2 := ((hmemB x').mp hx').2 B hB l hl l' hl'
      rw [units_mul_eq_mul_iff] at h1 h2
      rw [← h1, ← h2]
    have h1 := ((hmemB a₁).mp ha₁B).2 B hB l hl l' hl'
    rw [units_mul_eq_mul_iff] at h1 ⊢
    rw [h1]

    exact (mem_hull.mp hz l l' hlink a₁ ha₁B).symm
  have he := card_hull_mul hBflat.1
  rw [hBflat.2, ← hmin,mul_comm (2^k)] at he
  have hp := Nat.eq_of_mul_eq_mul_left (card_pos.mpr hBflat.1) he
  have mono : StrictMono (fun u : ℕ => (2:ℕ)^u) := by
    apply strictMono_nat_of_lt_succ
    intro u
    rw [pow_succ]
    have h : 0 < (2:ℕ)^u := by positivity
    omega
  exact ⟨hBflat,mono.injective hp⟩
end MaximalRelevantVariables.Uniqueness
#print axioms MaximalRelevantVariables.Uniqueness.minimum_flat

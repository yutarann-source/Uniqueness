module
public import FullParity
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι : Type} [DecidableEq ι]

/-- Multiplication of signs encodes XOR, and -1 encodes the bit one. -/
def subsetTransform (g : Finset ι → ℤˣ) (S : Finset ι) := ∏ T ∈ S.powerset, g T

lemma subset_step (g : Finset ι → ℤˣ) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    subsetTransform g (insert i S) =
      subsetTransform g S * subsetTransform (fun T => g (insert i T)) S :=
  prod_powerset_insert hi _

theorem subset_inversion (g : Finset ι → ℤˣ) (S : Finset ι) :
    subsetTransform (subsetTransform g) S = g S := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp [subsetTransform]
  | @insert i S hi ih =>
    rw [subset_step _ hi,ih]
    let h := fun T => g (insert i T)
    have he : subsetTransform (fun T => subsetTransform g (insert i T)) S =
        subsetTransform (subsetTransform g) S * subsetTransform (subsetTransform h) S := by
      change (∏ T ∈ S.powerset, subsetTransform g (insert i T)) =
        (∏ T ∈ S.powerset, subsetTransform g T) * ∏ T ∈ S.powerset, subsetTransform h T
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun T ht => subset_step g
        (fun e => hi (mem_powerset.mp ht e))
    rw [he,ih,ih,← mul_assoc,Int.units_mul_self,one_mul]

def signs (S : Finset ι) (i : ι) : ℤˣ := if i ∈ S then -1 else 1

def anfSign (f : (ι → ℤˣ) → ℤˣ) := subsetTransform (fun S => f (signs S))

def nonlinearAt (f : (ι → ℤˣ) → ℤˣ) (i : ι) :=
  ∃ S, i ∈ S ∧ 2 ≤ S.card ∧ anfSign f S = -1

variable [Fintype ι]

theorem anf_expansion (f : (ι → ℤˣ) → ℤˣ) (x : ι → ℤˣ) :
    subsetTransform (anfSign f) (univ.filter fun i => x i = -1) = f x := by
  rw [anfSign,subset_inversion]
  apply congrArg f
  funext i
  rcases Int.units_eq_one_or (x i) with h|h <;> simp [signs,h]

theorem no_nonlinear_iff (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    ¬ nonlinearAt f i ↔ ∃ u : ℤˣ, ∀ x, f (flip i x) = u * f x := by
  constructor
  · intro hn
    refine ⟨anfSign f {i},fun x => ?_⟩
    have step (S : Finset ι) (hi : i ∉ S) :
        subsetTransform (anfSign f) (insert i S) = anfSign f {i} * subsetTransform (anfSign f) S := by
      rw [subset_step _ hi,mul_comm]
      congr 1
      unfold subsetTransform
      rw [prod_eq_single ∅]
      · simp
      · intro T ht he
        have hn' : i ∉ T := fun h => hi (mem_powerset.mp ht h)
        rcases Int.units_eq_one_or (anfSign f (insert i T)) with h|h
        · exact h
        · exact False.elim (hn ⟨insert i T,by simp,by
            rw [card_insert_of_notMem hn']
            have := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
            omega,h⟩)
      · simp
    have pos (y : ι → ℤˣ) (hy : y i = 1) : f (flip i y) = anfSign f {i} * f y := by
      rw [← anf_expansion f (flip i y),← anf_expansion f y]
      have he : (univ.filter fun j => flip i y j = -1) =
          insert i (univ.filter fun j => y j = -1) := by
        ext j
        by_cases e : j = i <;> simp [flip,Function.update_apply,e,hy]
      rw [he,step _ (by simp [hy])]
    rcases Int.units_eq_one_or (x i) with h|h
    · exact pos x h
    · have he := pos (flip i x) (by simp [flip,h])
      have hh : flip i (flip i x) = x := (flipEquiv i).left_inv x
      rw [hh] at he
      rw [he,← mul_assoc,Int.units_mul_self,one_mul]
  · rintro ⟨u,hu⟩ ⟨S,hi,hs,hh⟩
    let T := S.erase i
    have ht : i ∉ T := notMem_erase _ _
    have he : S = insert i T := (insert_erase hi).symm
    rw [he,anfSign,subset_step _ ht] at hh
    have hv (A : Finset ι) (ha : A ∈ T.powerset) :
        f (signs (insert i A)) = u * f (signs A) := by
      rw [← hu]
      apply congrArg f
      have ha' : i ∉ A := fun h => ht (mem_powerset.mp ha h)
      funext j
      by_cases hj : j = i <;> simp [signs,flip,hj,ha']
    unfold subsetTransform at hh
    rw [prod_congr rfl hv,prod_mul_distrib,prod_const,card_powerset] at hh
    have hp : u ^ (2^T.card) = 1 := by
      obtain ⟨m,hm⟩ : ∃ m, T.card = m+1 := ⟨S.card-2,by unfold T;rw [card_erase_of_mem hi];omega⟩
      rw [hm,pow_succ,mul_comm _ 2,pow_mul,sq,Int.units_mul_self,one_pow]
    rw [hp,one_mul,Int.units_mul_self] at hh
    exact units_ne_neg_self 1 hh

theorem parity_nonlinear (f : (ι → ℤˣ) → ℤˣ) {i : ι} (hi : i ∈ relSet f) :
    i ∈ relSet (fullParity f) ↔ nonlinearAt f i := by
  rw [← not_iff_not,fullParity_irrelevant,no_nonlinear_iff]
  constructor
  · exact fun h => ⟨-1,fun x => by simpa using h x⟩
  · rintro ⟨u,hu⟩
    rcases Int.units_eq_one_or u with rfl|rfl
    · obtain ⟨x,hx⟩ := mem_relSet.mp hi
      exact False.elim (hx (by simpa [flip] using hu x))
    · simpa using hu

end MaximalRelevantVariables.Uniqueness

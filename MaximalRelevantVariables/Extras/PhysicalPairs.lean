module
public import ClausePartition
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {ι J κ : Type}

def pairSigns (e : ι ⊕ ι ↪ κ) (x : κ → ℤˣ) (i : ι) := x (e (.inl i)) * x (e (.inr i))

def pairCoordinates (ι : Type) :
    (ι ⊕ ι → ℤˣ) ≃ ((ι → ℤˣ) × (ι → ℤˣ)) where
  toFun x := (fun i => x (.inl i) * x (.inr i),fun i => x (.inl i))
  invFun y := Sum.elim y.2 (fun i => y.2 i * y.1 i)
  left_inv x := by
    funext j
    rcases j with i|i <;> simp [← mul_assoc,Int.units_mul_self]
  right_inv y := by
    ext i <;> simp [← mul_assoc,Int.units_mul_self]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem uniform_pairs (e : ι ⊕ ι ↪ κ) (G : (ι → ℤˣ) → ℝ) :
    (∑ x, G (pairSigns e x)) / 2^Fintype.card κ =
      (∑ y, G y) / 2^Fintype.card ι := by
  let H := fun x => G ((pairCoordinates ι x).1)
  have he := sum_comp_sEmb e (fun _ => 1) H
  have hh (x : κ → ℤˣ) : H (sEmb e (fun _ => 1) x) = G (pairSigns e x) := by
    apply congrArg G
    funext i
    simp [pairCoordinates,sEmb,pairSigns]
  have hs : ∑ x, H x = (∑ y, G y) * 2^Fintype.card ι := by
    rw [show (∑ x, H x) = ∑ z : (ι → ℤˣ) × (ι → ℤˣ), G z.1 from
      (pairCoordinates ι).sum_comp (fun z => G z.1),Fintype.sum_prod_type]
    simp [mul_sum,mul_comm]
  rw [hs,Fintype.card_sum,pow_add] at he
  simp_rw [hh] at he
  rw [div_eq_div_iff (by positivity) (by positivity)]
  apply mul_right_cancel₀ (by positivity : (2:ℝ)^Fintype.card ι ≠ 0)
  linear_combination he

omit [Fintype κ] [DecidableEq κ] in
theorem physical_common [Fintype J] {k : ℕ} (P : BoxCover ι J k)
    (e : ι ⊕ ι ↪ κ) (hk : 0 < k) (ht : P.used.card+1 = 2^k) :
    ∃ a b : κ, a ≠ b ∧ ∀ j, ∃ s : ℤˣ, ∀ x : κ → ℤˣ,
      (∀ i ∈ P.fixed j, pairSigns e x i = P.value j i) → x a = s * x b := by
  obtain ⟨i,hi⟩ := P.common hk ht
  refine ⟨e (.inl i),e (.inr i),e.injective.ne (by simp),fun j => ⟨P.value j i,fun x h => ?_⟩⟩
  rw [← h i (hi j),pairSigns,mul_assoc,Int.units_mul_self,mul_one]

end MaximalRelevantVariables.Uniqueness

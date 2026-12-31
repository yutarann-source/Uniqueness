module
public import Immunity
public import Labeled
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {n k : ℕ}

theorem count_zero (n : ℕ) : countB 0 n = 2 := by
  have he (f : BooleanFunction n) : DegLE (toReal f) 0 ↔ ConstantSign f := by
    constructor
    · exact fun h => constant_of_no_mask f fun S hs => h S (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
    · intro h S hs
      rw [constant_spectrum h,ite_eq_right (nonempty_iff_ne_empty.mp (card_pos.mp hs))]
  unfold countB BoundedCube
  simpa only [Fintype.card_subtype,he] using constant_count n

theorem resilience_at_least (h : k+1 ≤ n) :
    resilientCount n (n-(k+1)) = countB k n := by
  rw [exact_count,show n-(k+1)=n-k-1 by omega]
  rw [← parity_count h,resilientCount]
  exact Fintype.card_congr (Equiv.refl _)

theorem resilience_exact (h : k+2 ≤ n) :
    exactResCount n (n-(k+2)) = countB (k+1) n - countB k n := by
  rw [exact_res_sub,resilience_at_least h,show n-(k+2)+1=n-(k+1) by omega,
    resilience_at_least (by omega)]

theorem resilience_boundary (h : 2 ≤ n) :
    resilientCount n (n-2) = 2*n+2 ∧ exactResCount n (n-2) = 2*n := by
  have hh := resilience_at_least (k := 1) h
  have he := resilience_exact (k := 0) h
  simpa [count_zero,count_linear] using And.intro hh he

theorem immune_at_least (h : 3*k < n) :
    immuneCount n (n-(k+1)) = countB k n + 2 := by
  rw [immune_count (by omega),resilience_at_least (by omega)]

theorem count_mono (d n : ℕ) : countB d n ≤ countB (d+1) n := by
  apply Fintype.card_le_of_injective
    (fun f : BoundedCube d n => (⟨f.val,fun S h => f.property S (by omega)⟩ : BoundedCube (d+1) n))
  exact fun _ _ h => Subtype.ext (congrArg (fun z : BoundedCube (d+1) n => z.val) h)

end MaximalRelevantVariables.Uniqueness

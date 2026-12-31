module

public import MaximalRelevantVariables.Grafting
public import MaximalRelevantVariables.Saturation

public section

namespace MaximalRelevantVariables.Uniqueness

open Finset

/-- Root case of 4D after the branch decomposition and the degree estimate
for V = b f₋. The upper bound and the induction hypothesis are at degree k+1. -/
theorem root_recovery {n k : ℕ} (f u g : BooleanFunction n) {a b : Fin n} (hab : a ≠ b)
    (hu : Canonical u (k + 1))
    (hf : ∀ x, f x = if x a = x b then x a * u x else g x)
    (Y : Finset (Fin n)) (hy : Y.card = R (k + 1)) (hs : Y ⊆ relSet g)
    (hdis : Disjoint (relSet u) Y) (ha : a ∉ relSet u ∪ Y) (hb : b ∉ relSet u ∪ Y)
    (hd : DegLE (toReal (fun x => x b * g x)) (k + 1))
    (hr : R (k + 1) = 3 * 2 ^ k - 2) (ih : UniqueAt (k + 1)) :
    Canonical f (k + 2) := by
  let V : BooleanFunction n := fun x => x b * g x
  have hv : Y ⊆ relSet V := by
    intro i hi
    have hbi : b ≠ i := fun e => hb (mem_union_right _ (e.symm ▸ hi))
    obtain ⟨x, hx⟩ := mem_relSet.mp (hs hi)
    apply mem_relSet.mpr
    refine ⟨x, ?_⟩
    simp only [V, Function.update_of_ne hbi]
    exact fun he => hx (mul_left_cancel he)
  obtain ⟨he, hc⟩ := classify_saturated V hd Y hy hv hr ih
  have hneg : relSet (fun x => -V x) = Y := by
    rw [he]
    ext i
    simp [mem_relSet, IsRel]
  have hg := graft hu hc.neg (a := a) (b := b) (by rwa [hneg]) hab
    (by rwa [hneg]) (by rwa [hneg])
  have heq : f = fun x => if x a = x b then x a * u x else x a * -V x := by
    funext x
    rw [hf]
    split
    · rfl
    next h =>
      have hsq : x a * x a = 1 := by rcases Int.units_eq_one_or (x a) with e | e <;> simp [e]
      have hba := Int.units_ne_iff_eq_neg.mp (Ne.symm h)
      simp [V, hba, ← mul_assoc, hsq]
  rw [heq]
  exact hg

end MaximalRelevantVariables.Uniqueness

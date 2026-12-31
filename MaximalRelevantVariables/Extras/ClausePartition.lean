module
public import PartitionClassification
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness.BoxCover
open Finset
open scoped Classical
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {k : ℕ}
    (P : BoxCover ι J k)

def clause (j : J) (x : ι → ℤˣ) : Prop := ∃ i ∈ P.fixed j, x i = -P.value j i

omit [Fintype ι] [Fintype J] [DecidableEq ι] in
lemma falsifies (j : J) (x : ι → ℤˣ) :
    ¬ P.clause j x ↔ ∀ i ∈ P.fixed j, x i = P.value j i := by
  simp [clause,← Int.units_ne_iff_eq_neg]

omit [Fintype ι] [Fintype J] [DecidableEq ι] in
theorem unsatisfiable (x : ι → ℤˣ) : ∃! j, ¬ P.clause j x := by
  simp_rw [P.falsifies]
  exact P.partition x

omit [Fintype ι] [Fintype J] [DecidableEq ι] in
theorem deletion (j : J) (x : ι → ℤˣ) :
    (∀ l, l ≠ j → P.clause l x) ↔ ∀ i ∈ P.fixed j, x i = P.value j i := by
  obtain ⟨l,hl,hu⟩ := P.unsatisfiable x
  rw [← P.falsifies]
  constructor
  · intro h
    have e : l = j := by by_contra hn; exact hl (h l hn)
    exact e ▸ hl
  · intro h r hr
    by_contra hn
    exact hr ((hu r hn).trans (hu j h).symm)

omit [Fintype ι] [Fintype J] in
theorem saturation (j : J) (a : ι) (ha : a ∉ P.fixed j) (s : ℤˣ) :
    ∃ x, (P.clause j x ∨ x a = s) ∧ ∀ l, l ≠ j → P.clause l x := by
  refine ⟨Function.update (P.value j) a s,Or.inr (Function.update_self _ _ _),?_⟩
  rw [P.deletion]
  exact fun i hi => Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi)) _ _

omit [Fintype ι] in
theorem deficiency (ht : P.used.card+1 = 2^k) (hr : Fintype.card J = 2^k) :
    Fintype.card J = P.used.card + 1 := hr.trans ht.symm

theorem reducible (hk : 1 < k) (ht : P.used.card+1 = 2^k) :
    ∃ (i : ι) (B : Finset J), 1 < B.card ∧ B.card < Fintype.card J ∧
      ∀ x : ι → ℤˣ, (∃ j ∈ B, ¬ P.clause j x) ↔ x i = 1 := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  obtain ⟨i,hi⟩ := P.common (by omega) ht
  let B := univ.filter fun j => P.value j i = 1
  have hc : B.card = 2^m := by
    simpa only [B,Side,Fintype.card_subtype] using (P.branch i hi 1).rows
  have hp : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) (by omega)
  refine ⟨i,B,by omega,by rw [P.rows,pow_succ];omega,fun x => ?_⟩
  constructor
  · rintro ⟨j,hj,h⟩
    exact ((P.falsifies j x).mp h i (hi j)).trans (mem_filter.mp hj).2
  · intro hx
    obtain ⟨j,hj,_⟩ := P.partition x
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(hj i (hi j)).symm.trans hx⟩,(P.falsifies j x).mpr hj⟩

end MaximalRelevantVariables.Uniqueness.BoxCover

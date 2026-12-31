module
public import Solution
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Solved form. Each eliminated coordinate is pinned or signed relative to a free one. -/
structure SignedCell (ι : Type) where
  T : Finset ι
  ref : ι → Option ι
  ε : ι → ℤˣ
  free : ∀ i ∈ T, ∀ j, ref i = some j → j ∉ T

variable (C : SignedCell ι)

def targetSign (i : ι) (x : ι → ℤˣ) := C.ε i * Option.elim (C.ref i) 1 x
def pinSign (i : ι) := if C.ref i = none then sgn (C.ε i) else 1
def cellFactor (i : ι) (x : ι → ℤˣ) :=
  pinSign C i * (sgn (x i) + sgn (targetSign C i x)) / 2
def cellNorm (x : ι → ℤˣ) := ∏ i ∈ C.T, cellFactor C i x
def cellPoints := univ.filter fun x : ι → ℤˣ => ∀ i ∈ C.T, x i = targetSign C i x
def cellLift (x : ι → ℤˣ) := fun i => if i ∈ C.T then targetSign C i x else x i
def cellParam (φ : (ι → ℤˣ) → ℝ) (x : ι → ℤˣ) :=
  φ (cellLift C x) * cellNorm C (cellLift C x)

lemma target_agree {i} (hi : i ∈ C.T) {x y : ι → ℤˣ}
    (h : ∀ j ∈ C.Tᶜ, x j = y j) : targetSign C i x = targetSign C i y := by
  unfold targetSign
  cases he : C.ref i with
  | none => rfl
  | some j => simp [h j (mem_compl.mpr (C.free i hi j he))]

lemma lift_free (x : ι → ℤˣ) {i} (hi : i ∈ C.Tᶜ) : cellLift C x i = x i :=
  ite_eq_right (mem_compl.mp hi)

lemma lift_cell (x : ι → ℤˣ) : cellLift C x ∈ cellPoints C := by
  refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
  rw [target_agree C hi (x := cellLift C x) (y := x) (fun _ hj => lift_free C x hj)]
  exact ite_eq_left hi

lemma lift_unique (x : ι → ℤˣ) {y} (hy : y ∈ cellPoints C)
    (h : ∀ j ∈ C.Tᶜ, x j = y j) : cellLift C x = y := by
  funext i
  by_cases hi : i ∈ C.T
  · rw [cellLift,ite_eq_left hi,target_agree C hi h,← (mem_filter.mp hy).2 i hi]
  · exact (lift_free C x (mem_compl.mpr hi)).trans (h i (mem_compl.mpr hi))

lemma param_free (φ : (ι → ℤˣ) → ℝ) : DependsOn (cellParam C φ) C.Tᶜ := by
  intro x y h
  have he := lift_unique C x (lift_cell C y) (fun j hj => (h j hj).trans (lift_free C y hj).symm)
  simp [cellParam,he]

lemma pinSign_sq (i : ι) : pinSign C i ^ 2 = 1 := by
  unfold pinSign
  split <;> simp [sgn_sq]

lemma cell_square (x : ι → ℤˣ) : cellNorm C x ^ 2 = if x ∈ cellPoints C then 1 else 0 := by
  unfold cellNorm
  by_cases hx : x ∈ cellPoints C
  · rw [ite_eq_left hx,← prod_pow]
    refine prod_eq_one fun i hi => ?_
    rw [cellFactor,← (mem_filter.mp hx).2 i hi,div_pow,mul_pow,pinSign_sq,← two_mul,mul_pow,sgn_sq]
    norm_num
  · rw [ite_eq_right hx]
    simp [cellPoints] at hx
    obtain ⟨i,hi,hn⟩ := hx
    rw [prod_eq_zero hi (by simp [cellFactor,sgn_eq_neg_of_ne hn]),zero_pow (by decide : 2 ≠ 0)]

lemma factor_cell {φ : (ι → ℤˣ) → ℝ} (h : ∀ x, x ∉ cellPoints C → φ x = 0)
    (x : ι → ℤˣ) : φ x = cellNorm C x * cellParam C φ x := by
  have hs := cell_square C x
  by_cases hx : x ∈ cellPoints C
  · rw [ite_eq_left hx] at hs
    rw [cellParam,lift_unique C x hx (fun _ _ => rfl)]
    linear_combination -φ x * hs
  · rw [ite_eq_right hx] at hs
    rw [h x hx,sq_eq_zero_iff.mp hs,zero_mul]

lemma cell_degree : DegLE (cellNorm C) C.T.card := by
  refine DegLE.prod_card _ fun i _ => ?_
  have h (j : ι) : DegLE (fun x : ι → ℤˣ => sgn (x j)) 1 := by
    simpa [chi_singleton,show chi {j} = (fun x => sgn (x j)) from funext (chi_singleton j)] using degLE_chi {j}
  have ht : DegLE (fun x => sgn (targetSign C i x)) 1 := by
    unfold targetSign
    cases C.ref i with
    | none => exact degLE_const (ι := ι) (sgn (C.ε i * 1)) 1
    | some j => simpa [sgn_mul] using (h j).const_mul (sgn (C.ε i))
  refine (((h i).add ht).const_mul (pinSign C i / 2)).congr fun x => ?_
  unfold cellFactor
  ring

lemma cell_flip_zero {φ : (ι → ℤˣ) → ℝ} {j : ι}
    (hφ : ∀ x, φ (flip j x) = φ x) {U : Finset ι} (hj : j ∈ U) : fourier φ U = 0 := by
  have h : ∑ x, φ x * chi U x = 0 := by
    refine sum_eq_zero_of_flip_neg j _ fun x => ?_
    show φ (flip j x) * chi U (flip j x) = -(φ x * chi U x)
    rw [hφ, chi_flip_of_mem hj]
    ring
  simp only [fourier, h, mul_zero]


private lemma flip_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → ℤˣ) : flip i x j = x j := by
  simp [flip,h]

lemma cell_top {ψ : (ι → ℤˣ) → ℝ} (hψ : DependsOn ψ C.Tᶜ)
    {U : Finset ι} (hU : U ⊆ C.Tᶜ) {N : Finset ι} (hn : N ⊆ C.T) :
    fourier (fun x => (∏ i ∈ N, cellFactor C i x) * ψ x) (N ∪ U) =
      (∏ i ∈ N, pinSign C i / 2) * fourier ψ U := by
  induction N using Finset.induction_on with
  | empty => simp
  | @insert i N hi ih =>
    have hit := hn (mem_insert_self i N)
    have hN : N ⊆ C.T := fun _ h => hn (mem_insert_of_mem h)
    let g := fun x => (∏ j ∈ N, cellFactor C j x) * ψ x
    have hf (x : ι → ℤˣ) (j) (hj : j ∈ C.Tᶜ) : flip i x j = x j :=
      flip_apply_of_ne (fun h : j = i => mem_compl.mp hj (h.symm ▸ hit)) x
    have hz : fourier (fun x => g x * sgn (targetSign C i x)) (insert i (N ∪ U)) = 0 := by
      refine cell_flip_zero (fun x => ?_) (mem_insert_self _ _)
      simp only [g,target_agree C hit (hf x),hψ _ _ (hf x)]
      congr 2
      refine prod_congr rfl fun j hj => ?_
      rw [cellFactor,cellFactor,target_agree C (hN hj) (hf x),
        flip_apply_of_ne (fun h : j = i => hi (h ▸ hj))]
    have hfun : (fun x => (∏ j ∈ insert i N, cellFactor C j x) * ψ x) =
        fun x => pinSign C i / 2 * (g x * chi {i} x + g x * sgn (targetSign C i x)) := by
      funext x
      rw [prod_insert hi,chi_singleton,cellFactor]
      unfold g
      ring
    have hiu : i ∉ N ∪ U := fun h => (mem_union.mp h).elim hi (fun u => mem_compl.mp (hU u) hit)
    rw [hfun,insert_union,fourier_const_mul,fourier_add,hz,add_zero,fourier_mul_chi,
      MaximalRelevantVariables.symmDiff_singleton_of_mem (mem_insert_self _ _),
      erase_insert hiu,prod_insert hi,mul_assoc]
    exact congrArg _ (ih hN)

theorem signed_cell_degree_iff {ψ : (ι → ℤˣ) → ℝ} (hψ : DependsOn ψ C.Tᶜ) (e : ℕ) :
    DegLE (fun x => cellNorm C x * ψ x) (C.T.card + e) ↔ DegLE ψ e := by
  refine ⟨fun h U hu => ?_, fun h => (cell_degree C).mul h⟩
  by_cases hs : U ⊆ C.Tᶜ
  · have hd : Disjoint C.T U := disjoint_right.mpr fun _ h => mem_compl.mp (hs h)
    have h0 := cell_top C hψ hs (Subset.refl C.T)
    rw [show fourier (fun x => (∏ i ∈ C.T, cellFactor C i x) * ψ x) (C.T ∪ U) = 0 from
      h _ (by rw [card_union_of_disjoint hd]; omega)] at h0
    refine (mul_eq_zero.mp h0.symm).resolve_left (prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (fun hz => ?_) (by norm_num))
    have h1 := pinSign_sq C i
    rw [hz] at h1
    norm_num at h1
  · exact fourier_eq_zero_of_dependsOn hψ hs

theorem signed_cell_card :
    2^C.T.card * (cellPoints C).card = 2^Fintype.card ι := by
  let extn := fun z : (↥(C.Tᶜ) → ℤˣ) => fun i => if h : i ∈ C.Tᶜ then z ⟨i,h⟩ else 1
  let e : ↥(cellPoints C) ≃ (↥(C.Tᶜ) → ℤˣ) :=
    { toFun := fun x j => x.val j
      invFun := fun z => ⟨cellLift C (extn z),lift_cell C _⟩
      left_inv := fun x => Subtype.ext (lift_unique C _ x.property (by
        intro j hj
        simp only [extn,dite_eq_left hj]))
      right_inv := fun z => funext fun j => by
        change cellLift C (extn z) j = _
        rw [lift_free C _ j.property]
        simp only [extn,dite_eq_left j.property] }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_units_int,Fintype.card_coe,card_compl] at h
  rw [h,← pow_add,Nat.add_sub_of_le (card_le_univ C.T)]

theorem signed_cell_exact {ψ : (ι → ℤˣ) → ℝ} (hψ : DependsOn ψ C.Tᶜ) {U : Finset ι}
    (hu : fourier ψ U ≠ 0) (hd : DegLE ψ U.card) :
    DegLE (fun x => cellNorm C x * ψ x) (C.T.card + U.card) ∧
    (C.T ∪ U).card = C.T.card + U.card ∧
    fourier (fun x => cellNorm C x * ψ x) (C.T ∪ U) ≠ 0 := by
  have hs : U ⊆ C.Tᶜ := Classical.byContradiction fun h => hu (fourier_eq_zero_of_dependsOn hψ h)
  refine ⟨(cell_degree C).mul hd,card_union_of_disjoint
    (disjoint_right.mpr fun _ h => mem_compl.mp (hs h)),?_⟩
  unfold cellNorm
  rw [cell_top C hψ hs Subset.rfl]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => div_ne_zero (fun hz => ?_) two_ne_zero) hu
  have h1 := pinSign_sq C i
  rw [hz] at h1
  norm_num at h1

end MaximalRelevantVariables.Uniqueness


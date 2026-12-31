module
public import MaximalRelevantVariables.BadHitBase
/-! Lemma 9, balance and dichotomy for the restricted class. -/
@[expose] public section
set_option linter.unusedSectionVars false
namespace MaximalRelevantVariables.Uniqueness.Hit
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/- Coordinate pullbacks do not depend on the class of admissible functions. -/
export MaximalRelevantVariables.Lemma9 (pull chi_pull fourier_pull_eq fourier_pull_map
  exists_of_fourier_pull_ne_zero degLE_pull occurs_pull_iff not_occurs_pull localDeg_pull
  weight_toReal_pull weight_toReal_pull_of_notMem mem_relSet_pull notMem_relSet_pull
  degLE_toReal_pull)

lemma ncI_pull {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : ι → κ) (he : Function.Injective e) (g : (ι → ℤˣ) → ℤˣ) :
    ncI (toReal (fun y => g (pull e y))) = ncI (toReal g) :=
  Lemma9.ncI_pull e he g

/-! ### The construction of (7) with the indices of `T` fixed -/

/-- The fixed indices of the construction: `T` and the copies of `T ∩ V`. -/
def dblT (T V : Finset ι) : Finset (ι ⊕ V) := T.disjSum (T.subtype (· ∈ V))

lemma inl_mem_dblT {T V : Finset ι} {i : ι} : (Sum.inl i : ι ⊕ V) ∈ dblT T V ↔ i ∈ T := by
  simp [dblT]

lemma inr_mem_dblT {T V : Finset ι} {v : V} :
    (Sum.inr v : ι ⊕ V) ∈ dblT T V ↔ (v : ι) ∈ T := by
  simp [dblT]

lemma glue_dblT_inl {T V : Finset ι} (w y : ι ⊕ V → ℤˣ) (i : ι) :
    glue (dblT T V) w y (Sum.inl i) = glue T (pull Sum.inl w) (pull Sum.inl y) i := by
  simp only [glue, pull, inl_mem_dblT]

lemma neg_units_eq_iff_ne (u s : ℤˣ) : -u = s ↔ u ≠ s := by
  rw [Int.units_ne_iff_eq_neg, neg_eq_iff_eq_neg]

lemma dblIdx_of_mem {V : Finset ι} {i : ι} (hi : i ∈ V) : dblIdx V i = Sum.inr ⟨i, hi⟩ := by
  rw [dblIdx_apply, dite_eq_left hi]

lemma dblIdx_of_notMem {V : Finset ι} {i : ι} (hi : i ∉ V) : dblIdx V i = Sum.inl i := by
  rw [dblIdx_apply, dite_eq_right hi]

lemma dblIdx_ne_inl {V : Finset ι} {i : ι} (hi : i ∈ V) (i' : ι) :
    dblIdx V i' ≠ Sum.inl i := by
  by_cases hi' : i' ∈ V
  · rw [dblIdx_of_mem hi']
    exact Sum.inr_ne_inl
  · rw [dblIdx_of_notMem hi']
    intro h
    exact hi' (Sum.inl_injective h ▸ hi)

section DblSect

variable (F : (ι → ℤˣ) → ℤˣ) {p q : ι} {s : ℤˣ} {T V : Finset ι}

lemma sect_dbl_of_eq (hp : p ∈ T) (hq : q ∈ T) {w : ι ⊕ V → ℤˣ}
    (hw : w (Sum.inl p) * w (Sum.inl q) = s) :
    sect (dbl p q s V F) (dblT T V) w = fun y => sect F T (pull Sum.inl w) (pull Sum.inl y) := by
  funext y
  have hside : glue (dblT T V) w y (Sum.inl p) * glue (dblT T V) w y (Sum.inl q) = s := by
    rw [glue_dblT_inl, glue_dblT_inl]
    simpa [glue, pull, hp, hq] using hw
  simp only [sect]
  rw [dbl_of_mul_eq F hside]
  congr 1
  funext i
  exact glue_dblT_inl w y i

lemma otherPt_glue_dblT (hp : p ∈ T) (w y : ι ⊕ V → ℤˣ) :
    otherPt p V (glue (dblT T V) w y) = glue T (otherPt p V w) (pull (dblIdx V) y) := by
  funext i
  by_cases hiV : i ∈ V
  · rw [otherPt_of_mem p _ hiV]
    by_cases hiT : i ∈ T
    · simp [glue, inr_mem_dblT, hiT, otherPt_of_mem p w hiV]
    · simp [glue, inr_mem_dblT, hiT, pull, dblIdx_of_mem hiV]
  · by_cases hip : i = p
    · subst hip
      rw [otherPt_self hiV]
      simp [glue, inl_mem_dblT, hp, otherPt_self hiV]
    · rw [otherPt_of_notMem _ hiV hip]
      by_cases hiT : i ∈ T
      · simp [glue, inl_mem_dblT, hiT, otherPt_of_notMem w hiV hip]
      · simp [glue, inl_mem_dblT, hiT, pull, dblIdx_of_notMem hiV]

lemma sect_dbl_of_ne (hp : p ∈ T) (hq : q ∈ T) {w : ι ⊕ V → ℤˣ}
    (hw : w (Sum.inl p) * w (Sum.inl q) ≠ s) :
    sect (dbl p q s V F) (dblT T V) w =
      fun y => sect F T (otherPt p V w) (pull (dblIdx V) y) := by
  funext y
  have hside : glue (dblT T V) w y (Sum.inl p) * glue (dblT T V) w y (Sum.inl q) ≠ s := by
    rw [glue_dblT_inl, glue_dblT_inl]
    simpa [glue, pull, hp, hq] using hw
  simp only [sect]
  rw [dbl_of_mul_ne F hside, otherPt_glue_dblT hp]

lemma sum_sect_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (Φ : ((ι ⊕ V → ℤˣ) → ℤˣ) → ℝ) :
    ∑ w, Φ (sect (dbl p q s V F) (dblT T V) w) =
      2 ^ V.card * ∑ x : ι → ℤˣ, if x p * x q = s then
        Φ (fun y => sect F T x (pull Sum.inl y)) + Φ (fun y => sect F T x (pull (dblIdx V) y))
      else 0 := by
  have h1 : ∀ w : ι ⊕ V → ℤˣ, Φ (sect (dbl p q s V F) (dblT T V) w) =
      (if w (Sum.inl p) * w (Sum.inl q) = s then
        Φ (fun y => sect F T (pull Sum.inl w) (pull Sum.inl y)) else 0) +
      (if w (Sum.inl p) * w (Sum.inl q) = s then 0 else
        Φ (fun y => sect F T (otherPt p V w) (pull (dblIdx V) y))) := by
    intro w
    by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
    · rw [sect_dbl_of_eq F hp hq hw, ite_eq_left hw, ite_eq_left hw, add_zero]
    · rw [sect_dbl_of_ne F hp hq hw, ite_eq_right hw, ite_eq_right hw, zero_add]
  have h2 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
      Φ (fun y => sect F T (pull Sum.inl w) (pull Sum.inl y)) else 0) =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x p * x q = s then
        Φ (fun y => sect F T x (pull Sum.inl y)) else 0) :=
    sum_comp_inl_eq V (fun x => if x p * x q = s then
      Φ (fun y => sect F T x (pull Sum.inl y)) else 0)
  have h3 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then 0 else
      Φ (fun y => sect F T (otherPt p V w) (pull (dblIdx V) y))) =
      ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
        Φ (fun y => sect F T (pull Sum.inl w) (pull (dblIdx V) y)) else 0) := by
    refine (sum_otherPt_eq hpq hpV hqV (fun u x => if u = s then 0 else
      Φ (fun y => sect F T x (pull (dblIdx V) y)))).trans ?_
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
    · have : -(w (Sum.inl p) * w (Sum.inl q)) ≠ s := by
        rw [Ne, neg_units_eq_iff_ne, not_not]
        exact hw
      show (if -(w (Sum.inl p) * w (Sum.inl q)) = s then 0 else _) = _
      rw [ite_eq_right this, ite_eq_left hw]
      rfl
    · have : -(w (Sum.inl p) * w (Sum.inl q)) = s := (neg_units_eq_iff_ne _ _).mpr hw
      show (if -(w (Sum.inl p) * w (Sum.inl q)) = s then 0 else _) = _
      rw [ite_eq_left this, ite_eq_right hw]
  have h4 : ∑ w : ι ⊕ V → ℤˣ, (if w (Sum.inl p) * w (Sum.inl q) = s then
      Φ (fun y => sect F T (pull Sum.inl w) (pull (dblIdx V) y)) else 0) =
      2 ^ V.card * ∑ x : ι → ℤˣ, (if x p * x q = s then
        Φ (fun y => sect F T x (pull (dblIdx V) y)) else 0) :=
    sum_comp_inl_eq V (fun x => if x p * x q = s then
      Φ (fun y => sect F T x (pull (dblIdx V) y)) else 0)
  rw [sum_congr rfl fun w _ => h1 w, sum_add_distrib, h2, h3, h4, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

end DblSect

/-! ### Sides of an equation `x_p x_q = s` among the fixed indices -/

lemma mem_Yset_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Yset F T ↔ ∃ c, a ∈ relSet (sect F T c) := by
  constructor
  · intro ha
    obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
    obtain ⟨x, hx⟩ := mem_relSet.mp haR
    exact ⟨x, mem_relSet_sect_self haT hx⟩
  · rintro ⟨c, hc⟩
    exact relSet_sect_subset F T c hc

open Classical in
/-- The indices relevant in some restriction on the side `x_p x_q = s`. -/
noncomputable def Zs (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) : Finset ι :=
  univ.filter fun i => ∃ x : ι → ℤˣ, x p * x q = s ∧ i ∈ relSet (sect F T x)

open Classical in
lemma mem_Zs {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι} :
    i ∈ Zs F T p q s ↔ ∃ x : ι → ℤˣ, x p * x q = s ∧ i ∈ relSet (sect F T x) := by
  unfold Zs
  rw [mem_filter]
  exact and_iff_right (mem_univ i)

lemma Zs_subset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) :
    Zs F T p q s ⊆ Yset F T := fun i hi => by
  obtain ⟨x, -, hx⟩ := mem_Zs.mp hi
  exact relSet_sect_subset F T x hx

lemma Yset_eq_union (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) :
    Yset F T = Zs F T p q 1 ∪ Zs F T p q (-1) := by
  ext i
  rw [mem_union, mem_Yset_iff, mem_Zs, mem_Zs]
  constructor
  · rintro ⟨c, hc⟩
    rcases Int.units_eq_one_or (c p * c q) with h | h
    · exact Or.inl ⟨c, h, hc⟩
    · exact Or.inr ⟨c, h, hc⟩
  · rintro (⟨c, -, hc⟩ | ⟨c, -, hc⟩) <;> exact ⟨c, hc⟩

lemma mem_relSet_onSide_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} (hpq : p ≠ q)
    (hp : p ∈ T) (hq : q ∈ T) (s : ℤˣ) {i : ι} (hiT : i ∉ T) :
    i ∈ relSet (onSide p q s F) ↔ i ∈ Zs F T p q s := by
  have hip : i ≠ p := fun h => hiT (h ▸ hp)
  have hiq : i ≠ q := fun h => hiT (h ▸ hq)
  rw [mem_relSet, isRel_onSide_iff F hpq s hip hiq, mem_Zs]
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨x, hx, mem_relSet_sect_self hiT hne⟩
  · rintro ⟨x, hx, hrel⟩
    obtain ⟨-, z, hz⟩ := mem_relSet_sect_iff.mp hrel
    refine ⟨glue T x z, ?_, hz⟩
    simpa [glue, hp, hq] using hx

lemma mem_onlyOn_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} (hpq : p ≠ q) (hp : p ∈ T)
    (hq : q ∈ T) (s : ℤˣ) {i : ι} (hiT : i ∉ T) :
    i ∈ onlyOn F p q s ↔ i ∈ Zs F T p q s ∧ i ∉ Zs F T p q (-s) := by
  have hip : i ≠ p := fun h => hiT (h ▸ hp)
  have hiq : i ≠ q := fun h => hiT (h ▸ hq)
  rw [← mem_relSet_onSide_iff hpq hp hq s hiT, ← mem_relSet_onSide_iff hpq hp hq (-s) hiT]
  simp [onlyOn, hip, hiq]

lemma notMem_Zs_of_mem {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι}
    (hi : i ∈ T) : i ∉ Zs F T p q s := fun h =>
  (mem_sdiff.mp (Zs_subset F T p q s h)).2 hi

/-- `h_s(a)`: the average weight of `a` in the restrictions on the side `x_p x_q = s`. -/
noncomputable def hside (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) (a : ι) : ℝ :=
  (∑ x : ι → ℤˣ, if x p * x q = s then weight (toReal (sect F T x)) a else 0) /
    2 ^ Fintype.card ι

lemma hside_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (s : ℤˣ) (a : ι) :
    0 ≤ hside F T p q s a :=
  div_nonneg (sum_nonneg fun x _ => by split_ifs <;> simp [weight_nonneg]) (by positivity)

lemma hside_eq_zero {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {a : ι}
    (ha : a ∉ Zs F T p q s) : hside F T p q s a = 0 := by
  rw [hside]
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun x _ => ?_))
  split_ifs with hx
  · exact weight_toReal_of_notMem fun h => ha (mem_Zs.mpr ⟨x, hx, h⟩)
  · rfl

lemma ite_side_split (u : ℤˣ) (A : ℝ) :
    A = (if u = 1 then A else 0) + (if u = -1 then A else 0) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (units_ne_neg_self 1), add_zero]
  · rw [ite_eq_right (neg_units_ne_self 1), ite_eq_left rfl, zero_add]

lemma avgW_eq_hside (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (a : ι) :
    avgW F T a = hside F T p q 1 a + hside F T p q (-1) a := by
  rw [avgW, hside, hside, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => ite_side_split _ _

lemma dl_eq_sides (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) :
    dl F T = (∑ x : ι → ℤˣ, if x p * x q = 1 then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι +
      (∑ x : ι → ℤˣ, if x p * x q = -1 then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι := by
  rw [dl, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => ite_side_split _ _

section DblData

variable (F : (ι → ℤˣ) → ℤˣ) {p q : ι} {s : ℤˣ} {T V : Finset ι}

lemma Yset_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    Yset (dbl p q s V F) (dblT T V) =
      (Zs F T p q s).disjSum ((Zs F T p q s).subtype (· ∈ V)) := by
  ext k
  rw [mem_Yset_iff]
  rcases k with i | v
  · rw [inl_mem_disjSum, mem_Zs]
    constructor
    · rintro ⟨w, hw⟩
      by_cases hs : w (Sum.inl p) * w (Sum.inl q) = s
      · rw [sect_dbl_of_eq F hp hq hs] at hw
        exact ⟨pull Sum.inl w, hs, (mem_relSet_pull Sum.inl Sum.inl_injective _ i).mp hw⟩
      · rw [sect_dbl_of_ne F hp hq hs] at hw
        by_cases hiV : i ∈ V
        · exact absurd hw (notMem_relSet_pull (dblIdx V) (dblIdx V).injective _
            (dblIdx_ne_inl hiV))
        · rw [← dblIdx_of_notMem hiV] at hw
          refine ⟨otherPt p V w, ?_, (mem_relSet_pull (dblIdx V) (dblIdx V).injective _ i).mp hw⟩
          rw [otherPt_mul_otherPt hpq hpV hqV]
          exact (neg_units_eq_iff_ne _ _).mpr hs
    · rintro ⟨x, hx, hrel⟩
      refine ⟨Sum.elim x fun _ => 1, ?_⟩
      have hs : (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl p) *
          (Sum.elim x fun _ => 1 : ι ⊕ V → ℤˣ) (Sum.inl q) = s := hx
      rw [sect_dbl_of_eq F hp hq hs]
      exact (mem_relSet_pull Sum.inl Sum.inl_injective (sect F T x) i).mpr hrel
  · rw [inr_mem_disjSum, mem_subtype, mem_Zs]
    constructor
    · rintro ⟨w, hw⟩
      by_cases hs : w (Sum.inl p) * w (Sum.inl q) = s
      · rw [sect_dbl_of_eq F hp hq hs] at hw
        exact absurd hw (notMem_relSet_pull Sum.inl Sum.inl_injective _
          fun i h => Sum.inl_ne_inr h)
      · rw [sect_dbl_of_ne F hp hq hs] at hw
        have hv : dblIdx V v = Sum.inr v := dblIdx_of_mem v.2
        rw [← hv] at hw
        refine ⟨otherPt p V w, ?_, (mem_relSet_pull (dblIdx V) (dblIdx V).injective _ v).mp hw⟩
        rw [otherPt_mul_otherPt hpq hpV hqV]
        exact (neg_units_eq_iff_ne _ _).mpr hs
    · rintro ⟨x, hx, hrel⟩
      refine ⟨Sum.elim (Function.update x p (-x p)) fun k => x k, ?_⟩
      have hs : (Sum.elim (Function.update x p (-x p)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl p) *
          (Sum.elim (Function.update x p (-x p)) fun k => x k : ι ⊕ V → ℤˣ) (Sum.inl q) ≠ s := by
        rw [Sum.elim_inl, Sum.elim_inl, Function.update_self, Function.update_of_ne hpq.symm,
          neg_mul, hx]
        exact neg_units_ne_self s
      rw [sect_dbl_of_ne F hp hq hs, otherPt_elim hpV]
      have hv : dblIdx V v = Sum.inr v := dblIdx_of_mem v.2
      rw [← hv]
      exact (mem_relSet_pull (dblIdx V) (dblIdx V).injective (sect F T x) v).mpr hrel

lemma avgW_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (k : ι ⊕ V) :
    avgW (dbl p q s V F) (dblT T V) k =
      (∑ x : ι → ℤˣ, if x p * x q = s then
        weight (toReal (fun y => sect F T x (pull Sum.inl y))) k +
          weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) k else 0) /
        2 ^ Fintype.card ι := by
  rw [avgW, sum_sect_dbl F hpq hp hq hpV hqV (fun g => weight (toReal g) k), Fintype.card_sum,
    Fintype.card_coe, pow_add]
  field_simp

lemma avgW_dbl_inl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (i : ι) :
    avgW (dbl p q s V F) (dblT T V) (Sum.inl i) =
      (if i ∈ V then 1 else 2) * hside F T p q s i := by
  rw [avgW_dbl F hpq hp hq hpV hqV, hside, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h1 : weight (toReal (fun y : ι ⊕ V → ℤˣ => sect F T x (pull Sum.inl y))) (Sum.inl i) =
      weight (toReal (sect F T x)) i := weight_toReal_pull Sum.inl Sum.inl_injective _ i
  have h2 : weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) (Sum.inl i) =
      if i ∈ V then 0 else weight (toReal (sect F T x)) i := by
    split_ifs with hiV
    · exact weight_toReal_pull_of_notMem (dblIdx V) (dblIdx V).injective _ (dblIdx_ne_inl hiV)
    · rw [← dblIdx_of_notMem hiV]
      exact weight_toReal_pull (dblIdx V) (dblIdx V).injective _ i
  rw [h1, h2]
  split_ifs <;> ring

lemma avgW_dbl_inr (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V)
    (v : V) :
    avgW (dbl p q s V F) (dblT T V) (Sum.inr v) = hside F T p q s v := by
  rw [avgW_dbl F hpq hp hq hpV hqV, hside]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h1 : weight (toReal (fun y : ι ⊕ V → ℤˣ => sect F T x (pull Sum.inl y))) (Sum.inr v) = 0 :=
    weight_toReal_pull_of_notMem Sum.inl Sum.inl_injective _ fun i h => Sum.inl_ne_inr h
  have h2 : weight (toReal (fun y => sect F T x (pull (dblIdx V) y))) (Sum.inr v) =
      weight (toReal (sect F T x)) v := by
    rw [← dblIdx_of_mem v.2]
    exact weight_toReal_pull (dblIdx V) (dblIdx V).injective _ v
  rw [h1, h2, zero_add]

lemma dl_dbl (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    dl (dbl p q s V F) (dblT T V) =
      2 * ((∑ x : ι → ℤˣ, if x p * x q = s then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι) := by
  rw [dl, sum_sect_dbl F hpq hp hq hpV hqV (fun g => ncI (toReal g)), Fintype.card_sum,
    Fintype.card_coe, pow_add]
  have : ∀ x : ι → ℤˣ, (if x p * x q = s then
      ncI (toReal fun y => sect F T x (pull Sum.inl y)) +
        ncI (toReal fun y => sect F T x (pull (dblIdx V) y)) else 0) =
      2 * (if x p * x q = s then ncI (toReal (sect F T x)) else 0) := fun x => by
    rw [ncI_pull (Sum.inl : ι → ι ⊕ V) Sum.inl_injective,
      ncI_pull (dblIdx V) (dblIdx V).injective]
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => this x, ← mul_sum]
  field_simp

end DblData

lemma adm_dbl {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) {p q : ι}
    (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) (s : ℤˣ) (hne : (onlyOn F p q s).Nonempty) :
    Adm d e (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) := by
  have hpV := notMem_onlyOn_left F p q s
  refine ⟨degLE_dbl F h.1 hpq s hpV (notMem_onlyOn_right F p q s) (disjoint_onlyOn F p q s),
    (isMax_dbl F ⟨h.1, h.2.1⟩ hpq s hne).2, ?_,
    fun hc => h.2.2.2.1 (h.2.2.2.2 F ⟨h.1,h.2.1⟩ hpq s hne hc), h.2.2.2.2⟩
  intro w
  by_cases hw : w (Sum.inl p) * w (Sum.inl q) = s
  · rw [sect_dbl_of_eq F hp hq hw]
    exact degLE_toReal_pull Sum.inl Sum.inl_injective (h.2.2.1 _)
  · rw [sect_dbl_of_ne F hp hq hw]
    exact degLE_toReal_pull (dblIdx _) (dblIdx _).injective (h.2.2.1 _)

/-! ### The balance of weights on the two sides of an equation -/

lemma notMem_of_mem_Zs {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {p q : ι} {s : ℤˣ} {i : ι}
    (hi : i ∈ Zs F T p q s) : i ∉ T :=
  (mem_sdiff.mp (Zs_subset F T p q s hi)).2

lemma Qv_dbl {d : ℕ} (F : (ι → ℤˣ) → ℤˣ) {p q : ι} (hpq : p ≠ q) {s : ℤˣ} {T V : Finset ι}
    (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    Qv d (dbl p q s V F) (dblT T V) =
      ∑ i ∈ Zs F T p q s, (2 ^ d * ((if i ∈ V then 1 else 2) * hside F T p q s i)) ^ 2 +
      ∑ i ∈ (Zs F T p q s).filter (· ∈ V), (2 ^ d * hside F T p q s i) ^ 2 := by
  rw [Qv, Yset_dbl F hpq hp hq hpV hqV, sum_disjSum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Wv, avgW_dbl_inl F hpq hp hq hpV hqV]
  · rw [← sum_subtype_eq_sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [Wv, avgW_dbl_inr F hpq hp hq hpV hqV]

lemma card_Yset_dbl (F : (ι → ℤˣ) → ℤˣ) {p q : ι} (hpq : p ≠ q) {s : ℤˣ} {T V : Finset ι}
    (hp : p ∈ T) (hq : q ∈ T) (hpV : p ∉ V) (hqV : q ∉ V) :
    (Yset (dbl p q s V F) (dblT T V)).card =
      (Zs F T p q s).card + ((Zs F T p q s).filter (· ∈ V)).card := by
  rw [Yset_dbl F hpq hp hq hpV hqV, card_disjSum, card_subtype]

lemma Qv_le_of_card {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    {κ : Type} [Fintype κ] [DecidableEq κ] {G : (κ → ℤˣ) → ℤˣ} {U : Finset κ}
    (hadm : Adm d (d - j) G U) (hc : ((Yset G U).card : ℝ) = 2 ^ j * dl G U * Mx d j) :
    Qv d G U ≤ Qv d F T := by
  rcases (dl_nonneg G U).lt_or_eq with hpos | h0
  · refine h.qmax κ G U hadm ?_
    rw [ratio, hc, mul_div_cancel_left₀ _ (mul_pos (by positivity) hpos).ne']
  · rw [← h0, mul_zero, zero_mul, Nat.cast_eq_zero, card_eq_zero] at hc
    rw [Qv, hc, sum_empty]
    exact sum_nonneg fun a _ => sq_nonneg _

/-- If an index is relevant on only one side of `x_p x_q = σ`, the weights of the indices
relevant on both sides are balanced. -/
lemma balance {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) {p q : ι} (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) {σ : ℤˣ}
    (hV : (onlyOn F p q σ).Nonempty) {a : ι} (ha1 : a ∈ Zs F T p q 1)
    (ha2 : a ∈ Zs F T p q (-1)) :
    hside F T p q 1 a = hside F T p q (-1) a := by
  have hadm := h.adm
  have hmax : IsMax d F := ⟨hadm.1, hadm.2.1⟩
  have hcardV := card_onlyOn_eq F hmax hpq
  have hne : ∀ s : ℤˣ, (onlyOn F p q s).Nonempty := by
    intro s
    have h1 : 0 < (onlyOn F p q σ).card := card_pos.mpr hV
    rw [← card_pos]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;> omega
  have hpV : ∀ s, p ∉ onlyOn F p q s := fun s => notMem_onlyOn_left F p q s
  have hqV : ∀ s, q ∉ onlyOn F p q s := fun s => notMem_onlyOn_right F p q s
  have hadmS : ∀ s, Adm d (d - j) (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) :=
    fun s => adm_dbl hadm hpq hp hq s (hne s)
  have hfilt : ∀ s : ℤˣ, (Zs F T p q s).filter (· ∈ onlyOn F p q s) =
      Zs F T p q s \ Zs F T p q (-s) := by
    intro s
    ext i
    rw [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hi, hiV⟩
      exact ⟨hi, ((mem_onlyOn_iff hpq hp hq s (notMem_of_mem_Zs hi)).mp hiV).2⟩
    · rintro ⟨hi, hi'⟩
      exact ⟨hi, (mem_onlyOn_iff hpq hp hq s (notMem_of_mem_Zs hi)).mpr ⟨hi, hi'⟩⟩
  have hcardS : ∀ s : ℤˣ,
      ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) =
        (Zs F T p q s).card + (Zs F T p q s \ Zs F T p q (-s)).card := by
    intro s
    rw [card_Yset_dbl F hpq hp hq (hpV s) (hqV s), hfilt s]
    push_cast
    ring
  have hsum : ((Yset (dbl p q 1 (onlyOn F p q 1) F) (dblT T (onlyOn F p q 1))).card : ℝ) +
      (Yset (dbl p q (-1) (onlyOn F p q (-1)) F) (dblT T (onlyOn F p q (-1)))).card =
        2 * (Yset F T).card := by
    rw [hcardS, hcardS, neg_neg, Yset_eq_union F T p q]
    have h1 := card_sdiff_add_card (Zs F T p q 1) (Zs F T p q (-1))
    have h2 := card_sdiff_add_card (Zs F T p q (-1)) (Zs F T p q 1)
    rw [union_comm] at h2
    have h1' : ((Zs F T p q 1 \ Zs F T p q (-1)).card : ℝ) + (Zs F T p q (-1)).card =
        (Zs F T p q 1 ∪ Zs F T p q (-1)).card := by exact_mod_cast h1
    have h2' : ((Zs F T p q (-1) \ Zs F T p q 1).card : ℝ) + (Zs F T p q 1).card =
        (Zs F T p q 1 ∪ Zs F T p q (-1)).card := by exact_mod_cast h2
    linarith
  have hdlS : ∀ s, dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) =
      2 * ((∑ x : ι → ℤˣ, if x p * x q = s then ncI (toReal (sect F T x)) else 0) /
        2 ^ Fintype.card ι) :=
    fun s => dl_dbl F hpq hp hq (hpV s) (hqV s)
  have hdl := dl_eq_sides F T p q
  have hYF := h.card_Y hM
  have hle : ∀ s, ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) ≤
      2 ^ j * dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) * Mx d j :=
    fun s => card_Y_le (hadmS s)
  have heq : ∀ s, ((Yset (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s))).card : ℝ) =
      2 ^ j * dl (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) * Mx d j := by
    have h1 := hle 1
    have h2 := hle (-1)
    rw [hdlS] at h1 h2
    rw [hdl] at hYF
    intro s
    rw [hdlS]
    rcases Int.units_eq_one_or s with rfl | rfl <;> linarith
  have hQle : ∀ s, Qv d (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) ≤ Qv d F T :=
    fun s => Qv_le_of_card h (hadmS s) (heq s)
  have hQS : ∀ s, Qv d (dbl p q s (onlyOn F p q s) F) (dblT T (onlyOn F p q s)) =
      ∑ i ∈ Yset F T, ((2 ^ d * ((if i ∈ onlyOn F p q s then 1 else 2) * hside F T p q s i)) ^ 2 +
        if i ∈ onlyOn F p q s then (2 ^ d * hside F T p q s i) ^ 2 else 0) := by
    intro s
    rw [Qv_dbl F hpq hp hq (hpV s) (hqV s), sum_add_distrib]
    congr 1
    · exact sum_subset (Zs_subset F T p q s) fun i _ hi => by rw [hside_eq_zero hi]; ring
    · rw [sum_filter]
      exact sum_subset (Zs_subset F T p q s) fun i _ hi => by simp [hside_eq_zero hi]
  have hQF : Qv d F T =
      ∑ i ∈ Yset F T, (2 ^ d * (hside F T p q 1 i + hside F T p q (-1) i)) ^ 2 := by
    rw [Qv]
    refine sum_congr rfl fun i _ => ?_
    rw [Wv, avgW_eq_hside F T p q]
  set t : ι → ℝ := fun i =>
    ((2 ^ d * ((if i ∈ onlyOn F p q 1 then 1 else 2) * hside F T p q 1 i)) ^ 2 +
      if i ∈ onlyOn F p q 1 then (2 ^ d * hside F T p q 1 i) ^ 2 else 0) +
    ((2 ^ d * ((if i ∈ onlyOn F p q (-1) then 1 else 2) * hside F T p q (-1) i)) ^ 2 +
      if i ∈ onlyOn F p q (-1) then (2 ^ d * hside F T p q (-1) i) ^ 2 else 0) -
    2 * (2 ^ d * (hside F T p q 1 i + hside F T p q (-1) i)) ^ 2 with ht
  have hsumt : ∑ i ∈ Yset F T, t i ≤ 0 := by
    have h1 := hQle 1
    have h2 := hQle (-1)
    rw [hQS, hQF] at h1 h2
    simp only [ht]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    linarith
  have hpt : ∀ i ∈ Yset F T, t i = if i ∈ Zs F T p q 1 ∧ i ∈ Zs F T p q (-1) then
      2 * (2 ^ d) ^ 2 * (hside F T p q 1 i - hside F T p q (-1) i) ^ 2 else 0 := by
    intro i hi
    have hiT := (mem_sdiff.mp hi).2
    have hV1 := mem_onlyOn_iff (F := F) hpq hp hq 1 hiT
    have hV2 := mem_onlyOn_iff (F := F) hpq hp hq (-1) hiT
    rw [neg_neg] at hV2
    simp only [ht]
    by_cases h1 : i ∈ Zs F T p q 1 <;> by_cases h2 : i ∈ Zs F T p q (-1)
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => (hV1.mp h').2 h2
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => (hV2.mp h').2 h1
      simp only [n1, n2, h1, h2, and_self, ↓reduceIte]
      ring
    · have m1 : i ∈ onlyOn F p q 1 := hV1.mpr ⟨h1, h2⟩
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => h2 (hV2.mp h').1
      simp only [m1, n2, h1, h2, and_false, ↓reduceIte]
      rw [hside_eq_zero h2]
      ring
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => h1 (hV1.mp h').1
      have m2 : i ∈ onlyOn F p q (-1) := hV2.mpr ⟨h2, h1⟩
      simp only [n1, m2, h1, h2, false_and, ↓reduceIte]
      rw [hside_eq_zero h1]
      ring
    · have n1 : i ∉ onlyOn F p q 1 := fun h' => h1 (hV1.mp h').1
      have n2 : i ∉ onlyOn F p q (-1) := fun h' => h2 (hV2.mp h').1
      simp only [n1, n2, h1, h2, and_false, ↓reduceIte]
      rw [hside_eq_zero h1, hside_eq_zero h2]
      ring
  have ht0 : ∀ i ∈ Yset F T, 0 ≤ t i := fun i hi => by
    rw [hpt i hi]
    split_ifs <;> positivity
  have hzero := (sum_eq_zero_iff_of_nonneg ht0).mp (le_antisymm hsumt (sum_nonneg ht0)) a
    (Zs_subset F T p q 1 ha1)
  rw [hpt a (Zs_subset F T p q 1 ha1), ite_eq_left ⟨ha1, ha2⟩] at hzero
  have hD : (0 : ℝ) < 2 * (2 ^ d) ^ 2 := by positivity
  have := (mul_eq_zero.mp hzero).resolve_left hD.ne'
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-! ### The coefficient of a top term as a function of the fixed signs -/

/-- `a_S(ε)`: the coefficient of `x^S` in the restriction `F_ε`. -/
noncomputable def coefFn (F : (ι → ℤˣ) → ℤˣ) (T S : Finset ι) (c : ι → ℤˣ) : ℝ :=
  fourier (toReal (sect F T c)) S

lemma coefFn_eq_sum (F : (ι → ℤˣ) → ℤˣ) {T S : Finset ι} (hST : Disjoint S T) (c : ι → ℤˣ) :
    coefFn F T S c =
      ∑ W : Finset ι, (if W ⊆ T then fourier (toReal F) (S ∪ W) else 0) * chi W c := by
  rw [coefFn, toReal_sect, fourier_comp_glue]
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun U => U ∩ T) (fun W => S ∪ W) (fun U _ => ?_) (fun W hW => ?_)
    (fun U hU => ?_) (fun W hW => ?_) (fun U hU => ?_)
  · simp [inter_subset_right]
  · simp only [mem_filter, mem_univ, true_and] at hW ⊢
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hST, sdiff_eq_empty_iff_subset.mpr hW,
      union_empty]
  · simp only [mem_filter, mem_univ, true_and] at hU
    rw [← hU, sdiff_union_inter]
  · simp only [mem_filter, mem_univ, true_and] at hW
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hST, empty_union,
      inter_eq_left.mpr hW]
  · simp only [mem_filter, mem_univ, true_and] at hU
    rw [← hU, sdiff_union_inter]

lemma fourier_coefFn (F : (ι → ℤˣ) → ℤˣ) {T S : Finset ι} (hST : Disjoint S T) (W : Finset ι) :
    fourier (coefFn F T S) W = if W ⊆ T then fourier (toReal F) (S ∪ W) else 0 :=
  fourier_of_eq_sum (c := fun W => if W ⊆ T then fourier (toReal F) (S ∪ W) else 0)
    (coefFn_eq_sum F hST) W

lemma degLE_coefFn {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : DegLE (toReal F) d) {T S : Finset ι}
    (hST : Disjoint S T) (hS : S.card = e) (hej : e + j = d) : DegLE (coefFn F T S) j := by
  intro W hW
  rw [fourier_coefFn F hST]
  split_ifs with hWT
  · refine hF _ ?_
    rw [card_union_of_disjoint (disjoint_of_subset_right hWT hST)]
    omega
  · rfl

lemma chi_antipode (W : Finset ι) (x : ι → ℤˣ) :
    chi W (fun i => -x i) = (-1) ^ W.card * chi W x := by
  have h : ∀ i, sgn (-x i) = -1 * sgn (x i) := fun i => by rw [sgn_neg]; ring
  rw [chi, chi]
  simp_rw [h]
  rw [prod_mul_distrib, prod_const]

lemma coefFn_neg {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : IsMax d F) {T S : Finset ι}
    (hST : Disjoint S T) (hS : S.card = e) (hej : e + j = d) (x : ι → ℤˣ) :
    coefFn F T S (fun i => -x i) = (-1) ^ j * coefFn F T S x := by
  rw [coefFn_eq_sum F hST, coefFn_eq_sum F hST, mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [chi_antipode]
  split_ifs with hWT
  · by_cases h0 : fourier (toReal F) (S ∪ W) = 0
    · rw [h0]
      ring
    · have hpar := parity_of_maximizer hF.1 hF.2 h0
      rw [card_union_of_disjoint (disjoint_of_subset_right hWT hST)] at hpar
      have : (-1 : ℝ) ^ W.card = (-1) ^ j := by
        rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := j)]
        congr 1
        omega
      rw [this]
      ring
  · ring

lemma coefFn_congr (F : (ι → ℤˣ) → ℤˣ) (T S : Finset ι) {x y : ι → ℤˣ}
    (h : ∀ i ∈ T, x i = y i) : coefFn F T S x = coefFn F T S y := by
  rw [coefFn, coefFn, sect_eq_of_eqOn F T fun i hi => h i (mem_inter.mp hi).1]

lemma card_mul_le_sum_weight {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    {S : Finset ι} {a : ι} (ha : a ∈ S) (P : Finset (ι → ℤˣ))
    (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) :
    (P.card : ℝ) * (1 / 2) ^ e ≤ ∑ x ∈ P, weight (toReal (sect F T x)) a := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => weight_ge_of_mem (hadm.2.2.1 x) (mem_relSet_of_fourier (hP x hx) ha)

lemma two_pow_mul_half_pow {d e j : ℕ} (hej : e + j = d) :
    (2 : ℝ) ^ d * (1 / 2) ^ e = 2 ^ j := by
  rw [← hej, pow_add, mul_right_comm, ← mul_pow]
  norm_num

lemma Wv_ge_of_support {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    (hej : e + j = d) {S : Finset ι} {a : ι} (ha : a ∈ S) (P : Finset (ι → ℤˣ))
    (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) :
    2 ^ j * (P.card : ℝ) / 2 ^ Fintype.card ι ≤ Wv d F T a := by
  have h1 := card_mul_le_sum_weight hadm ha P hP
  have h2 : ∑ x ∈ P, weight (toReal (sect F T x)) a ≤ ∑ x, weight (toReal (sect F T x)) a :=
    sum_le_univ_sum_of_nonneg fun x => weight_nonneg _ a
  rw [Wv, avgW, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc 2 ^ j * (P.card : ℝ) = 2 ^ d * ((P.card : ℝ) * (1 / 2) ^ e) := by
        rw [← two_pow_mul_half_pow hej]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

lemma hside_ge_of_support {d e j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (hadm : Adm d e F T)
    (hej : e + j = d) {S : Finset ι} {a : ι} (ha : a ∈ S) {p q : ι} {σ : ℤˣ}
    (P : Finset (ι → ℤˣ)) (hP : ∀ x ∈ P, coefFn F T S x ≠ 0) (hPσ : ∀ x ∈ P, x p * x q = σ) :
    2 ^ j * (P.card : ℝ) / 2 ^ Fintype.card ι ≤ 2 ^ d * hside F T p q σ a := by
  have h1 := card_mul_le_sum_weight hadm ha P hP
  have h2 : ∑ x ∈ P, weight (toReal (sect F T x)) a ≤
      ∑ x : ι → ℤˣ, if x p * x q = σ then weight (toReal (sect F T x)) a else 0 := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_filter.mpr ⟨mem_univ x, hPσ x hx⟩) (fun x _ _ => weight_nonneg _ a)
  rw [hside, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc 2 ^ j * (P.card : ℝ) = 2 ^ d * ((P.card : ℝ) * (1 / 2) ^ e) := by
        rw [← two_pow_mul_half_pow hej]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

lemma Wv_eq_sides (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (p q : ι) (σ : ℤˣ) (a : ι) :
    Wv d F T a = 2 ^ d * hside F T p q σ a + 2 ^ d * hside F T p q (-σ) a := by
  rw [Wv, avgW_eq_hside F T p q, mul_add]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rfl
  · rw [neg_neg, add_comm]

lemma sum_update_side {p q : ι} (hpq : p ≠ q) (s : ℤˣ) (Φ : (ι → ℤˣ) → ℝ) :
    ∑ c : ι → ℤˣ, Φ (Function.update c p (s * c q)) =
      2 * ∑ c : ι → ℤˣ, if c p * c q = s then Φ c else 0 := by
  have h1 : ∀ c : ι → ℤˣ, Φ (Function.update c p (s * c q)) =
      (if c p * c q = s then Φ c else 0) + (if c p * c q = s then 0 else Φ (flip p c)) := by
    intro c
    by_cases hc : c p * c q = s
    · rw [ite_eq_left hc, ite_eq_left hc, ← units_mul_eq_iff_eq_mul.mp hc,
        Function.update_eq_self, add_zero]
    · rw [ite_eq_right hc, ite_eq_right hc, zero_add, flip, units_mul_ne_iff_eq_neg_mul.mp hc,
        neg_mul, neg_neg]
  have h2 : ∑ c : ι → ℤˣ, (if c p * c q = s then 0 else Φ (flip p c)) =
      ∑ c : ι → ℤˣ, if c p * c q = s then Φ c else 0 := by
    refine Fintype.sum_equiv (flipEquiv p) _ _ fun c => ?_
    show (if c p * c q = s then 0 else Φ (flip p c)) =
      if flip p c p * flip p c q = s then Φ (flip p c) else 0
    have e1 : flip p c p = -c p := by simp [flip]
    have e2 : flip p c q = c q := by simp [flip, Function.update_of_ne hpq.symm]
    rw [e1, e2, neg_mul]
    by_cases hc : c p * c q = s
    · rw [ite_eq_left hc, ite_eq_right fun h => (neg_units_eq_iff_ne _ _).mp h hc]
    · rw [ite_eq_right hc, ite_eq_left ((neg_units_eq_iff_ne _ _).mpr hc)]
  rw [sum_congr rfl fun c _ => h1 c, sum_add_distrib, h2]
  ring

lemma sect_onSide (F : (ι → ℤˣ) → ℤˣ) {T : Finset ι} {p q : ι} (hp : p ∈ T) (hq : q ∈ T)
    (s : ℤˣ) (c : ι → ℤˣ) :
    sect (onSide p q s F) T c = sect F T (Function.update c p (s * c q)) := by
  funext y
  simp only [sect, onSide]
  congr 1
  funext i
  by_cases hip : i = p
  · subst hip
    simp [glue, hp, hq]
  · by_cases hiT : i ∈ T
    · simp [glue, hiT, Function.update_of_ne hip, hq]
    · simp [glue, hiT, Function.update_of_ne hip]

/-- **(6)** on one side of an equation: an index relevant there has weight at least `1/2`. -/
lemma hside_ge_of_mem {d : ℕ} {F : (ι → ℤˣ) → ℤˣ} (hF : DegLE (toReal F) d) {T : Finset ι}
    {p q : ι} (hpq : p ≠ q) (hp : p ∈ T) (hq : q ∈ T) {s : ℤˣ} {a : ι}
    (ha : a ∈ Zs F T p q s) : 1 / 2 ≤ 2 ^ d * hside F T p q s a := by
  have haT := notMem_of_mem_Zs ha
  have haG := (mem_relSet_onSide_iff hpq hp hq s haT).mpr ha
  have hG : DegLE (toReal (onSide p q s F)) d :=
    hF.comp_of_degLE_chi (fun x => Function.update x p (s * x q)) (degLE_chi_update p q s)
  have hw := weight_ge_of_mem hG haG
  have h6 := weight_le_avg_restrict (toReal (onSide p q s F)) T haT
  have hsum : ∑ c : ι → ℤˣ, weight (fun x => toReal (onSide p q s F) (glue T c x)) a =
      2 * ∑ c : ι → ℤˣ, if c p * c q = s then weight (toReal (sect F T c)) a else 0 := by
    rw [← sum_update_side hpq s (fun c => weight (toReal (sect F T c)) a)]
    refine sum_congr rfl fun c _ => ?_
    rw [← sect_onSide F hp hq s c]
    rfl
  rw [hsum] at h6
  have hA := (mul_le_mul_of_nonneg_right hw (by positivity :
    (0 : ℝ) ≤ 2 ^ Fintype.card ι)).trans h6
  have h3 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 ^ d)
  have h2d : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, h2d, one_mul] at h3
  rw [hside, mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

/-! ### Flats from minimal supports -/

lemma flat_of_minSupport [Nonempty ι] {j : ℕ} {φ : (ι → ℤˣ) → ℝ} (hφ : DegLE φ j)
    (hmin : 2 ^ j * (univ.filter fun x => φ x ≠ 0).card = 2 ^ Fintype.card ι)
    (hpar : ∀ x, φ (fun i => -x i) ≠ 0 ↔ φ x ≠ 0) :
    IsFlat (univ.filter fun x => φ x ≠ 0) ∧ eqCount (univ.filter fun x => φ x ≠ 0) = j := by
  obtain ⟨c0, Bs, ε, rep, C, hC, -, -, -, hφeq⟩ := minSupport_structure_of_parity hφ hmin hpar
  set FB := univ.filter fun x => φ x ≠ 0 with hFB
  have hmem : ∀ x, x ∈ FB ↔ InBlockFlat ∅ c0 Bs ε x := by
    intro x
    rw [hFB, mem_filter, hφeq x]
    simp only [mem_univ, true_and]
    split_ifs with h
    · simp only [h, iff_true]
      exact mul_ne_zero hC (prod_ne_zero_iff.mpr fun B _ => pow_ne_zero _ (sgn_ne_zero _))
    · simp [h]
  have hcard : FB.card ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmin
    have : 0 < 2 ^ Fintype.card ι := by positivity
    omega
  obtain ⟨x0, hx0⟩ := card_ne_zero.mp hcard
  have hlink : ∀ B ∈ Bs, ∀ i ∈ B, ∀ i' ∈ B, Linked FB i i' := by
    intro B hB i hi i' hi' x hx y hy
    have h1 := ((hmem x).mp hx).2 B hB i hi i' hi'
    have h2 := ((hmem y).mp hy).2 B hB i hi i' hi'
    rw [units_mul_eq_mul_iff] at h1 h2
    rw [← h1, ← h2]
  have hhull : hull FB ⊆ FB := by
    intro z hz
    rw [hmem]
    refine ⟨fun i hi => absurd hi (notMem_empty i), fun B hB i hi i' hi' => ?_⟩
    have h1 := mem_hull.mp hz i i' (hlink B hB i hi i' hi') x0 hx0
    have h2 := ((hmem x0).mp hx0).2 B hB i hi i' hi'
    rw [units_mul_eq_mul_iff] at h2 ⊢
    rw [h2, h1]
  have hflat : IsFlat FB := ⟨⟨x0, hx0⟩, Subset.antisymm hhull (subset_hull FB)⟩
  refine ⟨hflat, ?_⟩
  have h1 := card_hull_mul hflat.1
  rw [hflat.2] at h1
  have hpos : 0 < FB.card := Nat.pos_of_ne_zero hcard
  have h2 : 2 ^ eqCount FB = 2 ^ j := by
    have h3 := h1.trans hmin.symm
    rw [mul_comm (2 ^ j)] at h3
    exact Nat.eq_of_mul_eq_mul_left hpos h3
  exact Nat.pow_right_injective le_rfl h2

lemma eqIdx_subset_of_flip {A : Finset (ι → ℤˣ)} (hA : A.Nonempty) {T : Finset ι}
    (hT : ∀ x i, i ∉ T → (flip i x ∈ A ↔ x ∈ A)) : eqIdx A ⊆ T := by
  intro i hi
  by_contra hiT
  obtain ⟨b, hb, hlink⟩ := mem_eqIdx.mp hi
  obtain ⟨x0, hx0⟩ := hA
  have h1 := hlink x0 hx0 (flip i x0) ((hT x0 i hiT).mpr hx0)
  rw [flip, Function.update_self, Function.update_of_ne hb, neg_mul] at h1
  exact units_ne_neg_self _ h1

lemma exists_eq_of_notMem_flat {A : Finset (ι → ℤˣ)} (hA : IsFlat A) {T : Finset ι}
    (hidx : eqIdx A ⊆ T) {x : ι → ℤˣ} (hx : x ∉ A) :
    ∃ p q : ι, ∃ σ : ℤˣ, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ x p * x q = -σ ∧
      ∀ y ∈ A, y p * y q = σ := by
  rw [← hA.2, mem_hull] at hx
  push Not at hx
  obtain ⟨p, q, hlink, z, hz, hne⟩ := hx
  have hpq : p ≠ q := by
    rintro rfl
    exact hne (by rw [Int.units_mul_self, Int.units_mul_self])
  exact ⟨p, q, z p * z q, hpq, hidx (mem_eqIdx.mpr ⟨q, hpq.symm, hlink⟩),
    hidx (mem_eqIdx.mpr ⟨p, hpq, hlink.symm⟩), Int.units_ne_iff_eq_neg.mp hne,
    fun y hy => hlink y hy z hz⟩

/-! ### The dichotomy for a term of top degree -/

lemma fourier_eq_zero_of_not_subset {e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι}
    (hsect : ∀ c, DegLE (toReal (sect F T c)) e) {S : Finset ι} (hST : Disjoint S T)
    (hS : S.card = e) {U : Finset ι} (hU : Disjoint U S) (hUT : ¬ U ⊆ T) :
    fourier (toReal F) (S ∪ U) = 0 := by
  have hU' : (U \ T).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact hUT
  have hS'T : Disjoint (S ∪ U \ T) T := disjoint_union_left.mpr ⟨hST, sdiff_disjoint⟩
  have hS'card : e < (S ∪ U \ T).card := by
    rw [card_union_of_disjoint (disjoint_of_subset_right sdiff_subset hU.symm)]
    have := card_pos.mpr hU'
    omega
  have h1 := fourier_coefFn F hS'T (U ∩ T)
  rw [ite_eq_left inter_subset_right, union_assoc, sdiff_union_inter] at h1
  rw [← h1]
  have : coefFn F T (S ∪ U \ T) = fun _ => 0 := funext fun x => hsect x _ hS'card
  rw [this, fourier_zero]

/-- **The dichotomy**: for a term of degree `e` of the restrictions, either every index of the
term has `W_a ≥ 5/4`, or some index of the term has `W_a ≥ 2`. -/
theorem dich {k j e : ℕ} (hS : FirstFailure k) (hej : e + j = k + 1) (hj : 1 ≤ j) (he : 1 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j) :
    Dich (k + 1) e F T := by
  intro S hTerm
  obtain ⟨hSY, hScard, c₀, hc₀⟩ := hTerm
  have hadm : Adm (k + 1) e F T := h.adm' hej
  have hmax : IsMax (k + 1) F := ⟨hadm.1, hadm.2.1⟩
  have hST : Disjoint S T := disjoint_left.mpr fun a ha => (mem_sdiff.mp (hSY ha)).2
  have hSnT : ∀ a ∈ S, a ∉ T := fun a ha => (mem_sdiff.mp (hSY ha)).2
  have hφdeg : DegLE (coefFn F T S) j := degLE_coefFn hadm.1 hST hScard hej
  have hφ0 : coefFn F T S c₀ ≠ 0 := hc₀
  rcases support_gap hφdeg hφ0 with hmin | hbig
  swap
  · left
    intro a ha
    have h1 := Wv_ge_of_support hadm hej ha (univ.filter fun x => coefFn F T S x ≠ 0)
      (fun x hx => (mem_filter.mp hx).2)
    have hbig' : (5 : ℝ) * 2 ^ Fintype.card ι ≤
        4 * (2 ^ j * ((univ.filter fun x => coefFn F T S x ≠ 0).card : ℝ)) := by
      exact_mod_cast hbig
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨a₁, ha₁⟩ : S.Nonempty := by
    rw [← card_pos, hScard]
    omega
  have : Nonempty ι := ⟨a₁⟩
  have hpar : ∀ x, coefFn F T S (fun i => -x i) ≠ 0 ↔ coefFn F T S x ≠ 0 := fun x => by
    rw [coefFn_neg hmax hST hScard hej x]
    exact ⟨fun h' h0 => h' (by rw [h0, mul_zero]),
      fun h' => mul_ne_zero (pow_ne_zero _ (by norm_num)) h'⟩
  obtain ⟨hflat, hcount⟩ := flat_of_minSupport hφdeg hmin hpar
  set FB := univ.filter fun x => coefFn F T S x ≠ 0 with hFB
  have hmemFB : ∀ x, x ∈ FB ↔ coefFn F T S x ≠ 0 := fun x => by
    rw [hFB, mem_filter]
    exact and_iff_right (mem_univ x)
  have hFBT : ∀ x i, i ∉ T → (flip i x ∈ FB ↔ x ∈ FB) := fun x i hi => by
    rw [hmemFB, hmemFB, coefFn_congr F T S fun i' hi' => ?_]
    have : i' ≠ i := fun h' => hi (h' ▸ hi')
    simp [flip, Function.update_of_ne this]
  have hidx : eqIdx FB ⊆ T := eqIdx_subset_of_flip hflat.1 hFBT
  have hc₀FB : c₀ ∈ FB := (hmemFB c₀).mpr hφ0
  have hone : 2 ^ j * (FB.card : ℝ) / 2 ^ Fintype.card ι = 1 := by
    have : (2 : ℝ) ^ j * FB.card = 2 ^ Fintype.card ι := by exact_mod_cast hmin
    rw [this, div_self (by positivity)]
  -- the data of an equation separating a point off `FB`
  have hsep : ∀ a ∈ S, ∀ x, x ∉ FB → F (flip a x) ≠ F x →
      ∃ p q : ι, ∃ σ : ℤˣ, p ≠ q ∧ p ∈ T ∧ q ∈ T ∧ (∀ y ∈ FB, y p * y q = σ) ∧
        a ∈ Zs F T p q σ ∧ a ∈ Zs F T p q (-σ) ∧ 1 ≤ 2 ^ (k + 1) * hside F T p q σ a := by
    intro a ha x hx hflip
    obtain ⟨p, q, σ, hpq, hp, hq, hxσ, hFBσ⟩ := exists_eq_of_notMem_flat hflat hidx hx
    refine ⟨p, q, σ, hpq, hp, hq, hFBσ, mem_Zs.mpr ⟨c₀, hFBσ c₀ hc₀FB,
      mem_relSet_of_fourier hφ0 ha⟩, mem_Zs.mpr ⟨x, hxσ, mem_relSet_sect_self (hSnT a ha) hflip⟩,
      ?_⟩
    rw [← hone]
    exact hside_ge_of_support hadm hej ha FB (fun y hy => (hmemFB y).mp hy) hFBσ
  by_cases hall : ∀ a ∈ S, ∀ x, x ∉ FB → F (flip a x) = F x
  · exfalso
    have hφ0' : ∀ x, x ∉ FB → coefFn F T S x = 0 := fun x hx => by
      by_contra h'
      exact hx ((hmemFB x).mpr h')
    have hparam : DegLE (param FB (coefFn F T S)) 0 :=
      (degLE_iff_param hflat hφ0' 0).mp (by rw [add_zero, hcount]; exact hφdeg)
    have hconst : ∀ x, param FB (coefFn F T S) x = fourier (param FB (coefFn F T S)) ∅ :=
      fun x => by
        rw [fourier_expansion (param FB (coefFn F T S)) x, sum_eq_single ∅]
        · rw [chi_empty, mul_one]
        · intro W _ hW
          rw [hparam W (card_pos.mpr (nonempty_iff_ne_empty.mpr hW)), zero_mul]
        · intro h'
          exact absurd (mem_univ _) h'
    set lam := fourier (param FB (coefFn F T S)) ∅ with hlam_def
    have hφu : ∀ x, coefFn F T S x = lam * uFlat FB x := fun x => by
      rw [eq_uFlat_mul_param hflat hφ0' x, hconst, mul_comm]
    have hlam : lam ≠ 0 := fun h0 => hφ0 (by rw [hφu, h0, zero_mul])
    have htop : ∀ U : Finset ι, Disjoint U S →
        fourier (toReal F) (S ∪ U) = lam * fourier (uFlat FB) U := by
      intro U hU
      by_cases hUT : U ⊆ T
      · have h1 := fourier_coefFn F hST U
        rw [ite_eq_left hUT] at h1
        rw [← h1, ← fourier_const_mul]
        exact congrArg (fun φ => fourier φ U) (funext hφu)
      · rw [fourier_eq_zero_of_dependsOn (dependsOn_uFlat FB) fun h' => hUT (h'.trans hidx),
          mul_zero]
        exact fourier_eq_zero_of_not_subset hadm.2.2.1 hST hScard hU hUT
    have hdeg := degLE_indicator_mul F hadm.1 hflat (S := S) (by rw [hScard, hcount]; omega)
      (by rw [hScard]; omega) (disjoint_of_subset_right hidx hST) hall hlam htop
    exact hS.no_flat ⟨hmax,hadm.2.2.2.1⟩ hflat (by rw [hcount]; omega)
      (by rw [hcount]; omega) hdeg
  push Not at hall
  by_cases hsome : ∃ a' ∈ S, ∀ x, x ∉ FB → F (flip a' x) = F x
  · right
    obtain ⟨a, haS, x, hx, hflip⟩ := hall
    obtain ⟨a', ha'S, ha'⟩ := hsome
    obtain ⟨p, q, σ, hpq, hp, hq, hFBσ, haσ, haσ', hge⟩ := hsep a haS x hx hflip
    have hV : (onlyOn F p q σ).Nonempty := by
      refine ⟨a', (mem_onlyOn_iff hpq hp hq σ (hSnT a' ha'S)).mpr ⟨mem_Zs.mpr ⟨c₀,
        hFBσ c₀ hc₀FB, mem_relSet_of_fourier hφ0 ha'S⟩, fun hz => ?_⟩⟩
      obtain ⟨z, hzσ, hrel⟩ := mem_Zs.mp hz
      obtain ⟨-, w, hw⟩ := mem_relSet_sect_iff.mp hrel
      refine hw (ha' _ fun hmem => ?_)
      have h1 := hFBσ _ hmem
      rw [glue_eqOn T z w p hp, glue_eqOn T z w q hq, hzσ] at h1
      exact neg_units_ne_self σ h1
    have hbal : hside F T p q 1 a = hside F T p q (-1) a := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact balance h hM hpq hp hq hV haσ haσ'
      · rw [neg_neg] at haσ'
        exact balance h hM hpq hp hq hV haσ' haσ
    have hbal' : hside F T p q (-σ) a = hside F T p q σ a := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact hbal.symm
      · rw [neg_neg]
        exact hbal
    refine ⟨a, haS, ?_⟩
    rw [Wv_eq_sides (k + 1) F T p q σ a, hbal']
    linarith
  · left
    push Not at hsome
    intro a haS
    obtain ⟨x, hx, hflip⟩ := hsome a haS
    obtain ⟨p, q, σ, hpq, hp, hq, -, -, haσ', hge⟩ := hsep a haS x hx hflip
    have h2 := hside_ge_of_mem hadm.1 hpq hp hq haσ'
    rw [Wv_eq_sides (k + 1) F T p q σ a]
    linarith

/-! ### (16) and the recursion -/

/-- The dichotomy for all maximizers in the relevant range. -/
def DichAll (k : ℕ) : Prop :=
  ∀ j e : ℕ, e + j = k + 1 → 1 ≤ j → 1 ≤ e → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (F : (κ → ℤˣ) → ℤˣ) (T : Finset κ), Good (k + 1) j F T → 0 < Mx (k + 1) j →
      Dich (k + 1) e F T

lemma two_mul_le_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

lemma R_ge {e : ℕ} (he : 3 ≤ e) : 10 ≤ R e := by
  have h1 := exact_size e (by omega)
  have : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma pos_V {k j : ℕ} (hD : DichAll k) (hj : 1 ≤ j) (hjd : j + 3 ≤ k + 1) :
    0 ≤ Vv (k + 1) j := by
  set e := k + 1 - j with he_def
  have hej : e + j = k + 1 := by omega
  have hR := R_ge (by omega : 3 ≤ e)
  have hR' : (10 : ℝ) ≤ R e := by exact_mod_cast hR
  rcases (Mx_nonneg (k + 1) j).lt_or_eq with hM | hM
  · obtain ⟨ι, _, _, F, T, h⟩ := exists_good hM
    have h15 := step15 hej (by omega) h hM (hD j e hej hj (by omega) ι F T h hM)
      (empty_subset _) (by rw [card_empty, Nat.cast_zero]; linarith)
    rw [sum_empty] at h15
    have hpos : 0 < 2 ^ j * dl F T := mul_pos (by positivity) (h.dl_pos hM)
    by_contra hneg
    push Not at hneg
    nlinarith
  · rw [Vv, ← hM]
    linarith

/-- **(16)**. -/
lemma step16 {k j : ℕ} (hD : DichAll k) (hj : 1 ≤ j) (hjd : j + 4 ≤ k + 1)
    (hV : 3 * Vv (k + 1) j ≤ 2 * ((((k + 1 : ℕ) : ℝ) - j - 1) / 2 ^ j)) :
    Vv (k + 1) (j + 1) ≤ Vv (k + 1) j - 1 +
      max 0 (3 * Vv (k + 1) j - (((k + 1 : ℕ) : ℝ) - j - 1) / 2 ^ j) / 2 := by
  set e := k + 1 - j with he_def
  have hej : e + j = k + 1 := by omega
  have he4 : 4 ≤ e := by omega
  have hcast : (((k + 1 : ℕ) : ℝ) - j - 1) = (e : ℝ) - 1 := by
    rw [he_def, Nat.cast_sub (by omega : j ≤ k + 1)]
  rw [hcast] at hV ⊢
  have hRe := R_formula (by omega : 1 ≤ e)
  have hpe : 2 * (e - 1) ≤ 2 ^ (e - 1) := two_mul_le_two_pow (by omega)
  have hpe' : (2 : ℝ) * ((e : ℝ) - 1) ≤ 2 ^ (e - 1) := by
    have : ((2 * (e - 1) : ℕ) : ℝ) ≤ ((2 ^ (e - 1) : ℕ) : ℝ) := by exact_mod_cast hpe
    push_cast [Nat.cast_sub (by omega : 1 ≤ e)] at this
    linarith
  have h2j : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have he1 : (3 : ℝ) ≤ (e : ℝ) - 1 := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast he4
    linarith
  rcases (Mx_nonneg (k + 1) j).lt_or_eq with hM | hM
  · obtain ⟨ι, _, _, F, T, h⟩ := exists_good hM
    have hDich := hD j e hej hj (by omega) ι F T h hM
    have hdl1 := dl_le_one F T
    have hdlpos := h.dl_pos hM
    set D := (2 : ℝ) ^ j * dl F T with hDdef
    have hDpos : 0 < D := mul_pos (by positivity) hdlpos
    set L := Lset (k + 1) e F T with hL
    have hR22 : 22 ≤ R e := by
      have h1 := exact_size e (by omega)
      have : 2 ^ 3 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨L0, hL0L, hL0c⟩ := exists_subset_card_eq (min_le_left L.card (R e - 5))
    have hL0c' : (L0.card : ℝ) ≤ R e - 5 := by
      have : L0.card ≤ R e - 5 := hL0c ▸ min_le_right _ _
      have : ((L0.card : ℕ) : ℝ) ≤ ((R e - 5 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 5 ≤ R e), Nat.cast_ofNat] at this
    have h15 := step15 hej (by omega) h hM hDich hL0L hL0c'
    have hquarter : ∀ {A : Finset ι}, A ⊆ L → (A.card : ℝ) / 4 ≤
        ∑ a ∈ A, (Wv (k + 1) F T a - 1) := fun {A} hA => by
      rw [div_eq_mul_inv, card_eq_sum_ones, Nat.cast_sum, sum_mul]
      refine sum_le_sum fun a ha => ?_
      have := hDich.five_fourths (hA ha)
      push_cast
      linarith
    have hq0 := hquarter hL0L
    have hVpos : 0 ≤ Vv (k + 1) j := by
      by_contra hneg
      push Not at hneg
      have : D * Vv (k + 1) j < 0 := mul_neg_of_pos_of_neg hDpos hneg
      have := (L0.card).cast_nonneg (α := ℝ)
      linarith
    have hDV : 3 * (D * Vv (k + 1) j) ≤ 2 * ((e : ℝ) - 1) := by
      have h1 : D * Vv (k + 1) j ≤ 2 ^ j * Vv (k + 1) j := by
        rw [hDdef, mul_assoc, mul_comm (dl F T), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hdl1
      have h2 : 3 * (2 ^ j * Vv (k + 1) j) ≤ 2 * ((e : ℝ) - 1) := by
        have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 ^ j)
        have h4 : (2 : ℝ) ^ j * (2 * (((e : ℝ) - 1) / 2 ^ j)) = 2 * ((e : ℝ) - 1) := by
          field_simp
        rw [h4] at h3
        linarith
      linarith
    have hlt : L0.card < R e - 5 := by
      have : (L0.card : ℝ) < R e - 5 := by
        rw [hRe]
        linarith
      have h' : ((L0.card : ℕ) : ℝ) < ((R e - 5 : ℕ) : ℝ) := by
        rwa [Nat.cast_sub (by omega : 5 ≤ R e), Nat.cast_ofNat]
      exact_mod_cast h'
    have hL0eq : L0 = L := by
      refine eq_of_subset_of_card_le hL0L ?_
      rcases min_choice L.card (R e - 5) with h' | h'
      · rw [hL0c, h']
      · rw [hL0c, h'] at hlt
        omega
    rw [hL0eq] at h15 hq0
    obtain ⟨A, hAL, hAc⟩ := exists_subset_card_eq (min_le_left L.card (e - 1))
    have hJ : ∀ S, IsTerm e F T S → Disjoint S (Iset (k + 1) F T) → ¬ Disjoint S (L \ A) := by
      intro S hS hSI hdis
      have hSL : S ⊆ L := fun a ha => mem_Lset.mpr ⟨S, hS, hSI, ha⟩
      have hSA : S ⊆ A := by
        intro a ha
        by_contra haA
        exact disjoint_left.mp hdis ha (mem_sdiff.mpr ⟨hSL ha, haA⟩)
      have := card_le_card hSA
      rw [hS.2.1, hAc] at this
      have := min_le_right L.card (e - 1)
      omega
    have h14 := step14 hej (by omega) h hM sdiff_subset hJ
    rw [card_sdiff_of_subset hAL, hAc] at h14
    have h2D : (2 : ℝ) ^ (j + 1) * dl F T = 2 * D := by rw [hDdef, pow_succ]; ring
    rw [h2D] at h14
    set m := max 0 (3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j) with hm
    have hm0 : 0 ≤ m := le_max_left _ _
    have hm1 : 3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j ≤ m := le_max_right _ _
    have hDe : D * (((e : ℝ) - 1) / 2 ^ j) = dl F T * ((e : ℝ) - 1) := by
      rw [hDdef]
      field_simp
    have hkey : 2 * D * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤ D * m := by
      rcases le_or_gt L.card (e - 1) with hc | hc
      · rw [min_eq_left hc, Nat.sub_self, Nat.cast_zero] at h14
        have : 0 ≤ ∑ a ∈ L, (Wv (k + 1) F T a - 1) := by
          have := (L.card).cast_nonneg (α := ℝ)
          linarith
        nlinarith
      · rw [min_eq_right hc.le, Nat.cast_sub hc.le, Nat.cast_sub (by omega : 1 ≤ e),
          Nat.cast_one] at h14
        have hDm : D * (3 * Vv (k + 1) j - ((e : ℝ) - 1) / 2 ^ j) ≤ D * m :=
          mul_le_mul_of_nonneg_left hm1 hDpos.le
        have hdle : dl F T * ((e : ℝ) - 1) ≤ (e : ℝ) - 1 := by nlinarith
        have : (L.card : ℝ) ≤ 4 * (D * Vv (k + 1) j) := by linarith
        nlinarith
    have : 2 * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤ m := by
      have h' : D * (2 * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1)) ≤ D * m := by linarith
      exact le_of_mul_le_mul_left h' hDpos
    linarith
  · exfalso
    have hVj : Vv (k + 1) j = R e - 1 := by
      rw [Vv, ← hM]
      ring
    rw [hVj, hRe] at hV
    have h3 : 2 * ((e : ℝ) - 1) / 2 ^ j ≤ (e : ℝ) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [mul_div_assoc'] at hV
    nlinarith

theorem dichAll {k : ℕ} (hS : FirstFailure k) : DichAll k :=
  fun _ _ hej hj he _ _ _ _ _ h hM => dich hS hej hj he h hM

theorem lemma9 {k : ℕ} (hS : FirstFailure k) (cfg : BadConfig k) :
    ((k : ℝ) + 3) ^ 2 < 2 ^ badG (k + 1) := by
  have hD := dichAll hS
  have hk := cfg.lowerK hS
  have hrec : Lemma9.RecHyp (k + 1) (badG (k + 1) + 1) (Vv (k + 1)) :=
    ⟨by push_cast; linarith [base_bound hS cfg], fun j hj hjd hV => step16 hD hj hjd hV,
      fun j hj hjd => pos_V hD hj hjd⟩
  have := Lemma9.numeric_final (by omega : 5 ≤ k+1) hrec
  rw [Nat.add_sub_cancel] at this
  push_cast at this
  convert this using 2
  ring

#print axioms dich
#print axioms lemma9
end MaximalRelevantVariables.Uniqueness.Hit

module
public import MaximalRelevantVariables.BadEnergy
public import MaximalRelevantVariables.Lemma9
/-! Lemma 9 with the maximum restricted to noncanonical functions. -/
@[expose] public section
set_option linter.unusedSectionVars false
namespace MaximalRelevantVariables.Uniqueness

namespace Hit
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `F` has degree at most `d` and `R_d` relevant variables, and fixing the coordinates in `T`
leaves degree at most `e`. -/
def Adm (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop :=
  DegLE (toReal F) d ∧ (relSet F).card = R d ∧ (∀ c, DegLE (toReal (sect F T c)) e) ∧
    (¬CanonicalOn F d) ∧ InverseAt d

open Classical in
/-- The indicator of a nonconstant function. -/
noncomputable def ncI (φ : (ι → ℤˣ) → ℝ) : ℝ := if ∃ y, Occurs φ y then 1 else 0

/-- The measure `δ` of the nonconstant restrictions. -/
noncomputable def dl (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  (∑ c, ncI (toReal (sect F T c))) / 2 ^ Fintype.card ι

/-- The relevant indices outside `T`. -/
noncomputable def Yset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι := relSet F \ T

/-- The ratio `|Y| / (2^j δ)`. -/
noncomputable def ratio (j : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  (Yset F T).card / (2 ^ j * dl F T)

/-- The expected weight `𝔼_ε w_a(F_ε)`. -/
noncomputable def avgW (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : ℝ :=
  (∑ c, weight (toReal (sect F T c)) a) / 2 ^ Fintype.card ι

/-- `W_a = 2^d 𝔼_ε w_a(F_ε)`. -/
noncomputable def Wv (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : ℝ :=
  2 ^ d * avgW F T a

/-- `∑_{a ∈ Y} W_a²`. -/
noncomputable def Qv (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : ℝ :=
  ∑ a ∈ Yset F T, Wv d F T a ^ 2

/-- The values of the ratio over all admissible pairs in degree `d - j`. -/
def ratioSet (d j : ℕ) : Set ℝ :=
  {r | ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U ∧ ratio j G U = r}

/-- The maximal ratio. -/
noncomputable def Mx (d j : ℕ) : ℝ := sSup (ratioSet d j)

/-- `V_j = R_{d-j} - 1 - max |Y| / (2^j δ)`. -/
noncomputable def Vv (d j : ℕ) : ℝ := (R (d - j) : ℝ) - 1 - Mx d j

/-- The values of `∑ W_a²` over the pairs attaining the maximal ratio. -/
def QSet (d j : ℕ) : Set ℝ :=
  {q | ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U ∧ ratio j G U = Mx d j ∧ Qv d G U = q}

/-! ### Finiteness -/

lemma sum_eq_pow_mul (K : Finset ι) (G : (ι → ℤˣ) → ℝ)
    (hG : ∀ x y : ι → ℤˣ, (∀ i ∈ K, x i = y i) → G x = G y) :
    ∑ c, G c = 2 ^ (Fintype.card ι - K.card) *
      ∑ u : {i // i ∈ K} → ℤˣ, G (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ K) (fun _ => ℤˣ)).symm.sum_comp,
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl fun v _ => hG _ (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)
    (fun i hi => by simp [Equiv.piEquivPiSubtypeProd, hi])]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_units_int, nsmul_eq_mul]
  push_cast
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

lemma exists_nat_sum {α : Type*} [Fintype α] (f : α → ℝ) (B : ℕ)
    (hf : ∀ a, ∃ n : ℕ, f a = n ∧ n ≤ B) : ∃ m : ℕ, ∑ a, f a = m ∧ m ≤ Fintype.card α * B := by
  choose n hn hnB using hf
  refine ⟨∑ a, n a, ?_, ?_⟩
  · rw [Nat.cast_sum]
    exact sum_congr rfl fun a _ => hn a
  · calc ∑ a, n a ≤ ∑ _a : α, B := sum_le_sum fun a _ => hnB a
      _ = Fintype.card α * B := by rw [sum_const, card_univ, smul_eq_mul]

lemma sect_eq_of_eqOn (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) {c c' : ι → ℤˣ}
    (h : ∀ i ∈ T ∩ relSet F, c i = c' i) : sect F T c = sect F T c' := by
  funext x
  refine apply_eq_of_disjoint_relSet (D := T \ relSet F) disjoint_sdiff_self_left fun i hi => ?_
  simp only [glue]
  by_cases hiT : i ∈ T
  · have hiR : i ∈ relSet F := by
      by_contra hc
      exact hi (mem_sdiff.mpr ⟨hiT, hc⟩)
    rw [ite_eq_left hiT, ite_eq_left hiT, h i (mem_inter.mpr ⟨hiT, hiR⟩)]
  · rw [ite_eq_right hiT, ite_eq_right hiT]

lemma ncI_nat (φ : (ι → ℤˣ) → ℝ) : ∃ n : ℕ, ncI φ = n ∧ n ≤ 1 := by
  unfold ncI
  split_ifs
  · exact ⟨1, by norm_num, le_rfl⟩
  · exact ⟨0, by norm_num, zero_le_one⟩

lemma weight_mul_pow_nat {φ : (ι → ℤˣ) → ℝ} {e : ℕ} (hφ : DegLE φ e) (y : ι) :
    ∃ n : ℕ, weight φ y * 2 ^ e = n ∧ n ≤ 2 ^ e := by
  by_cases hy : Occurs φ y
  · have hle := localDeg_le_of_degLE hφ y
    refine ⟨2 ^ (e - localDeg φ y), ?_, Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)⟩
    rw [weight_of_occurs hy]
    push_cast
    rw [show (2 : ℝ) ^ e = 2 ^ (e - localDeg φ y) * 2 ^ localDeg φ y by
      rw [← pow_add]; congr 1; omega]
    rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ _), mul_assoc, ← mul_pow]
    norm_num
  · exact ⟨0, by rw [weight_of_not_occurs hy, zero_mul, Nat.cast_zero], Nat.zero_le _⟩

lemma pow_div_pow_eq {b n N : ℕ} (hb : b ≤ n) (hbN : b ≤ N) (x : ℝ) :
    2 ^ (n - b) * x / 2 ^ n = x * 2 ^ (N - b) / 2 ^ N := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h1 : (2 : ℝ) ^ (n - b) * 2 ^ N = 2 ^ (N - b) * 2 ^ n := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc 2 ^ (n - b) * x * 2 ^ N = x * (2 ^ (n - b) * 2 ^ N) := by ring
    _ = x * (2 ^ (N - b) * 2 ^ n) := by rw [h1]
    _ = x * 2 ^ (N - b) * 2 ^ n := by ring

lemma dl_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) :
    ∃ m : ℕ, dl F T = m / 2 ^ R d ∧ m ≤ 2 ^ R d := by
  set K := T ∩ relSet F with hKdef
  have hK : K.card ≤ R d := h.2.1 ▸ card_le_card inter_subset_right
  have hKι : K.card ≤ Fintype.card ι := card_le_univ K
  rw [dl, sum_eq_pow_mul K _ (fun x y hxy => by rw [sect_eq_of_eqOn F T hxy])]
  obtain ⟨m, hm, hmB⟩ := exists_nat_sum _ 1 fun u : {i // i ∈ K} → ℤˣ =>
    ncI_nat (toReal (sect F T (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)))
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe, mul_one] at hmB
  refine ⟨m * 2 ^ (R d - K.card), ?_, ?_⟩
  · rw [hm, pow_div_pow_eq (N := R d) hKι hK]
    push_cast
    ring
  · calc m * 2 ^ (R d - K.card) ≤ 2 ^ K.card * 2 ^ (R d - K.card) :=
          Nat.mul_le_mul_right _ hmB
      _ = 2 ^ R d := by rw [← pow_add]; congr 1; omega

lemma Wv_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (he : e ≤ d)
    (a : ι) : ∃ n : ℕ, Wv d F T a = n / 2 ^ R d ∧ n ≤ 2 ^ (d + R d) := by
  set K := T ∩ relSet F with hKdef
  have hK : K.card ≤ R d := h.2.1 ▸ card_le_card inter_subset_right
  have hKι : K.card ≤ Fintype.card ι := card_le_univ K
  have hsum := sum_eq_pow_mul K (fun c => weight (toReal (sect F T c)) a * 2 ^ e)
    (fun x y hxy => by simp only [sect_eq_of_eqOn F T hxy])
  obtain ⟨m, hm, hmB⟩ := exists_nat_sum _ (2 ^ e) fun u : {i // i ∈ K} → ℤˣ =>
    weight_mul_pow_nat (h.2.2.1 (fun i => if h : i ∈ K then u ⟨i, h⟩ else 1)) a
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe] at hmB
  rw [hm, ← sum_mul] at hsum
  refine ⟨m * 2 ^ (d - e) * 2 ^ (R d - K.card), ?_, ?_⟩
  · have h2e : (2 : ℝ) ^ d = 2 ^ (d - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
    have hsum' : ∑ c, weight (toReal (sect F T c)) a =
        2 ^ (Fintype.card ι - K.card) * m / 2 ^ e := by
      rw [eq_div_iff (by positivity), hsum]
    rw [Wv, avgW, hsum', h2e]
    have := pow_div_pow_eq (N := R d) hKι hK (m * 2 ^ (d - e) : ℝ)
    push_cast
    field_simp
    field_simp at this
    linear_combination this
  · calc m * 2 ^ (d - e) * 2 ^ (R d - K.card)
        ≤ 2 ^ K.card * 2 ^ e * 2 ^ (d - e) * 2 ^ (R d - K.card) := by
          gcongr
      _ = 2 ^ (d + R d) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

lemma Qv_eq_nat {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (he : e ≤ d) :
    ∃ s : ℕ, Qv d F T = s / 4 ^ R d ∧ s ≤ R d * 4 ^ (d + R d) := by
  choose n hn hnB using Wv_eq_nat h he
  refine ⟨∑ a ∈ Yset F T, n a ^ 2, ?_, ?_⟩
  · have h4 : ((2 : ℝ) ^ R d) ^ 2 = 4 ^ R d := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Qv, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [hn a, div_pow, h4]
    push_cast
    ring
  · have hY : (Yset F T).card ≤ R d := h.2.1 ▸ card_le_card sdiff_subset
    calc ∑ a ∈ Yset F T, n a ^ 2 ≤ ∑ _a ∈ Yset F T, (2 ^ (d + R d)) ^ 2 :=
          sum_le_sum fun a _ => Nat.pow_le_pow_left (hnB a) 2
      _ = (Yset F T).card * 4 ^ (d + R d) := by
          rw [sum_const, smul_eq_mul, ← pow_mul, mul_comm (d + R d), pow_mul]
          norm_num
      _ ≤ R d * 4 ^ (d + R d) := Nat.mul_le_mul_right _ hY

lemma ratioSet_finite (d j : ℕ) : (ratioSet d j).Finite := by
  refine Set.Finite.subset ((range (R d + 1) ×ˢ range (2 ^ R d + 1)).image
    fun p : ℕ × ℕ => (p.1 : ℝ) / (2 ^ j * ((p.2 : ℝ) / 2 ^ R d))).finite_toSet ?_
  rintro r ⟨κ, _, _, G, U, hadm, rfl⟩
  obtain ⟨m, hm, hmB⟩ := dl_eq_nat hadm
  have hY : (Yset G U).card ≤ R d := hadm.2.1 ▸ card_le_card sdiff_subset
  simp only [coe_image, Set.mem_image, mem_coe, mem_product, mem_range]
  exact ⟨((Yset G U).card, m), ⟨by omega, by omega⟩, by rw [ratio, hm]⟩

lemma QSet_finite (d j : ℕ) : (QSet d j).Finite := by
  refine Set.Finite.subset ((range (R d * 4 ^ (d + R d) + 1)).image
    fun s : ℕ => (s : ℝ) / 4 ^ R d).finite_toSet ?_
  rintro q ⟨κ, _, _, G, U, hadm, -, rfl⟩
  obtain ⟨s, hs, hsB⟩ := Qv_eq_nat hadm (Nat.sub_le d j)
  simp only [coe_image, Set.mem_image, mem_coe, mem_range]
  exact ⟨s, by omega, hs.symm⟩

lemma Mx_nonneg (d j : ℕ) : 0 ≤ Mx d j := by
  refine Real.sSup_nonneg fun r ⟨κ, _, _, G, U, _, hr⟩ => ?_
  rw [← hr, ratio]
  have : 0 ≤ dl G U := by
    unfold dl
    refine div_nonneg (sum_nonneg fun c _ => ?_) (by positivity)
    unfold ncI
    split_ifs <;> norm_num
  positivity

lemma ratio_le_Mx {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d (d - j) F T) :
    ratio j F T ≤ Mx d j :=
  le_csSup (ratioSet_finite d j).bddAbove ⟨ι, _, _, F, T, h, rfl⟩

/-- A pair attaining the maximal ratio, with `∑ W_a²` maximal among those. -/
structure Good (d j : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop where
  adm : Adm d (d - j) F T
  att : ratio j F T = Mx d j
  qmax : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : (κ → ℤˣ) → ℤˣ) (U : Finset κ),
    Adm d (d - j) G U → ratio j G U = Mx d j → Qv d G U ≤ Qv d F T

lemma exists_good {d j : ℕ} (hM : 0 < Mx d j) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι),
      Good d j F T := by
  have hne : (ratioSet d j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [Mx, h, Real.sSup_empty] at hM
    exact lt_irrefl _ hM
  obtain ⟨κ, _, _, G, U, hadm, hr⟩ := hne.csSup_mem (ratioSet_finite d j)
  have hQne : (QSet d j).Nonempty := ⟨_, κ, _, _, G, U, hadm, hr, rfl⟩
  obtain ⟨κ', _, _, G', U', hadm', hr', hq'⟩ := hQne.csSup_mem (QSet_finite d j)
  refine ⟨κ', _, _, G', U', hadm', hr', fun κ'' _ _ G'' U'' h1 h2 => ?_⟩
  rw [hq']
  exact le_csSup (QSet_finite d j).bddAbove ⟨κ'', _, _, G'', U'', h1, h2, rfl⟩

/-! ### Restrictions -/

lemma glue_self (T : Finset ι) (x : ι → ℤˣ) : glue T x x = x := by
  funext i
  simp only [glue]
  split_ifs <;> rfl

lemma glue_flip_right {T : Finset ι} {a : ι} (ha : a ∉ T) (c z : ι → ℤˣ) :
    glue T c (flip a z) = flip a (glue T c z) := by
  funext i
  by_cases hia : i = a
  · subst hia
    simp [glue, flip, ha]
  · by_cases hi : i ∈ T
    · simp [glue, flip, hi, Function.update_of_ne hia]
    · simp [glue, flip, hi, Function.update_of_ne hia]

lemma glue_flip_right_mem {T : Finset ι} {a : ι} (ha : a ∈ T) (c z : ι → ℤˣ) :
    glue T c (flip a z) = glue T c z := by
  funext i
  by_cases hi : i ∈ T
  · simp [glue, hi]
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    simp [glue, flip, hi, Function.update_of_ne hia]

lemma glue_glue (T A : Finset ι) (c c' x : ι → ℤˣ) :
    glue T c (glue A c' x) = glue (T ∪ A) (glue T c c') x := by
  funext i
  by_cases hT : i ∈ T
  · simp [glue, hT]
  · by_cases hA : i ∈ A
    · simp [glue, hT, hA]
    · simp [glue, hT, hA]

lemma sect_sect (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) (c c' : ι → ℤˣ) :
    sect (sect F T c) A c' = sect F (T ∪ A) (glue T c c') := by
  funext x
  simp only [sect, glue_glue]

lemma sect_union (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) (c : ι → ℤˣ) :
    sect F (T ∪ A) c = sect (sect F T c) A c := by
  rw [sect_sect, glue_self]

lemma isRel_iff_flip {g : (ι → ℤˣ) → ℤˣ} {a : ι} : IsRel g a ↔ ∃ x, g (flip a x) ≠ g x :=
  Iff.rfl

lemma mem_relSet_sect_iff {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {c : ι → ℤˣ} {a : ι} :
    a ∈ relSet (sect F T c) ↔ a ∉ T ∧ ∃ z, F (flip a (glue T c z)) ≠ F (glue T c z) := by
  rw [mem_relSet, isRel_iff_flip]
  constructor
  · rintro ⟨z, hz⟩
    have haT : a ∉ T := fun haT => hz (by simp only [sect, glue_flip_right_mem haT])
    exact ⟨haT, z, by simpa only [sect, glue_flip_right haT] using hz⟩
  · rintro ⟨haT, z, hz⟩
    exact ⟨z, by simpa only [sect, glue_flip_right haT] using hz⟩

lemma relSet_sect_subset (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (c : ι → ℤˣ) :
    relSet (sect F T c) ⊆ Yset F T := by
  intro a ha
  obtain ⟨haT, z, hz⟩ := mem_relSet_sect_iff.mp ha
  exact mem_sdiff.mpr ⟨mem_relSet.mpr ⟨_, hz⟩, haT⟩

lemma relSet_sect_subset_self (g : (ι → ℤˣ) → ℤˣ) (A : Finset ι) (c : ι → ℤˣ) :
    relSet (sect g A c) ⊆ relSet g := by
  intro a ha
  obtain ⟨-, z, hz⟩ := mem_relSet_sect_iff.mp ha
  exact mem_relSet.mpr ⟨_, hz⟩

lemma mem_relSet_sect_self {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} (ha : a ∉ T)
    {x : ι → ℤˣ} (hx : F (flip a x) ≠ F x) : a ∈ relSet (sect F T x) :=
  mem_relSet_sect_iff.mpr ⟨ha, x, by rwa [glue_self]⟩

lemma degLE_sect_of_degLE {g : (ι → ℤˣ) → ℤˣ} {e : ℕ} (hg : DegLE (toReal g) e) (A : Finset ι)
    (c : ι → ℤˣ) : DegLE (toReal (sect g A c)) e := by
  intro U hU
  rw [toReal_sect, fourier_comp_glue]
  refine sum_eq_zero fun S hS => ?_
  simp only [mem_filter, mem_univ, true_and] at hS
  have : U.card ≤ S.card := by
    rw [← hS]
    exact card_le_card sdiff_subset
  rw [hg S (by omega), zero_mul]

lemma ncI_nonneg (φ : (ι → ℤˣ) → ℝ) : 0 ≤ ncI φ := by
  unfold ncI
  split_ifs <;> norm_num

lemma ncI_le_one (φ : (ι → ℤˣ) → ℝ) : ncI φ ≤ 1 := by
  unfold ncI
  split_ifs <;> norm_num

lemma ncI_toReal_of_mem {g : (ι → ℤˣ) → ℤˣ} {a : ι} (ha : a ∈ relSet g) : ncI (toReal g) = 1 := by
  unfold ncI
  rw [ite_eq_left ⟨a, (occurs_toReal_iff g a).mpr ha⟩]

lemma ncI_toReal_of_empty {g : (ι → ℤˣ) → ℤˣ} (h : relSet g = ∅) : ncI (toReal g) = 0 := by
  unfold ncI
  refine ite_eq_right fun ⟨a, ha⟩ => ?_
  have := (occurs_toReal_iff g a).mp ha
  rw [h] at this
  exact notMem_empty a this

lemma ncI_toReal_le {g g' : (ι → ℤˣ) → ℤˣ} (h : relSet g ⊆ relSet g') :
    ncI (toReal g) ≤ ncI (toReal g') := by
  rcases (relSet g).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [ncI_toReal_of_empty h0]
    exact ncI_nonneg _
  · rw [ncI_toReal_of_mem ha, ncI_toReal_of_mem (h ha)]

lemma dl_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : 0 ≤ dl F T :=
  div_nonneg (sum_nonneg fun c _ => ncI_nonneg _) (by positivity)

lemma dl_le_one (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : dl F T ≤ 1 := by
  rw [dl, div_le_one (by positivity)]
  calc ∑ c, ncI (toReal (sect F T c)) ≤ ∑ _c : ι → ℤˣ, (1 : ℝ) :=
        sum_le_sum fun c _ => ncI_le_one _
    _ = 2 ^ Fintype.card ι := by simp

lemma dl_pos_of_mem {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} (ha : a ∈ Yset F T) :
    0 < dl F T := by
  obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
  obtain ⟨x, hx⟩ := mem_relSet.mp haR
  refine div_pos (lt_of_lt_of_le ?_ (single_le_sum (fun c _ => ncI_nonneg _) (mem_univ x)))
    (by positivity)
  rw [ncI_toReal_of_mem (mem_relSet_sect_self haT hx)]
  norm_num

lemma card_Y_le {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d (d - j) F T) :
    ((Yset F T).card : ℝ) ≤ 2 ^ j * dl F T * Mx d j := by
  rcases (Yset F T).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0, card_empty, Nat.cast_zero]
    have := dl_nonneg F T
    have := Mx_nonneg d j
    positivity
  · have hdl := dl_pos_of_mem ha
    have hr := ratio_le_Mx h
    rw [ratio, div_le_iff₀ (by positivity)] at hr
    linarith

lemma Good.dl_pos {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) : 0 < dl F T := by
  rcases (dl_nonneg F T).lt_or_eq with hlt | heq
  · exact hlt
  · have := h.att
    rw [ratio, ← heq, mul_zero, div_zero] at this
    exact absurd this hM.ne

lemma Good.card_Y {d j : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hM : 0 < Mx d j) : ((Yset F T).card : ℝ) = 2 ^ j * dl F T * Mx d j := by
  have hdl := h.dl_pos hM
  have := h.att
  rw [ratio, div_eq_iff (by positivity)] at this
  linarith

/-! ### Weights of restrictions -/

lemma weight_le_one (φ : (ι → ℤˣ) → ℝ) (y : ι) : weight φ y ≤ 1 := by
  unfold weight
  split_ifs
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num

lemma weight_ge_of_mem {g : (ι → ℤˣ) → ℤˣ} {d : ℕ} (hg : DegLE (toReal g) d) {a : ι}
    (ha : a ∈ relSet g) : (1 / 2 : ℝ) ^ d ≤ weight (toReal g) a := by
  rw [weight_of_occurs ((occurs_toReal_iff g a).mpr ha)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hg a)

lemma weight_toReal_of_notMem {g : (ι → ℤˣ) → ℤˣ} {a : ι} (ha : a ∉ relSet g) :
    weight (toReal g) a = 0 :=
  weight_of_not_occurs fun h => ha ((occurs_toReal_iff g a).mp h)

lemma potential_le_ncI {g : (ι → ℤˣ) → ℤˣ} {e : ℕ} (hg : DegLE (toReal g) e) :
    potential (toReal g) ≤ ncI (toReal g) * (R e / 2 ^ e) := by
  rcases (relSet g).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [ncI_toReal_of_empty h0, zero_mul, potential]
    refine le_of_eq (sum_eq_zero fun y _ => weight_toReal_of_notMem ?_)
    rw [h0]
    exact notMem_empty y
  · rw [ncI_toReal_of_mem ha, one_mul]
    exact potential_le_R g hg

lemma sum_weight_le_potential (φ : (ι → ℤˣ) → ℝ) (Y : Finset ι) :
    ∑ a ∈ Y, weight φ a ≤ potential φ :=
  sum_le_univ_sum_of_nonneg fun a => weight_nonneg φ a

lemma avgW_nonneg (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : 0 ≤ avgW F T a :=
  div_nonneg (sum_nonneg fun c _ => weight_nonneg _ a) (by positivity)

lemma Wv_nonneg (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (a : ι) : 0 ≤ Wv d F T a :=
  mul_nonneg (by positivity) (avgW_nonneg F T a)

/-- **(6)**: `W_a ≥ 1` on `Y`. -/
lemma one_le_Wv {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) {a : ι}
    (ha : a ∈ Yset F T) : 1 ≤ Wv d F T a := by
  obtain ⟨haR, haT⟩ := mem_sdiff.mp ha
  have h1 := weight_le_avg_restrict (toReal F) T haT
  have h2 := weight_ge_of_mem h.1 haR
  have h3 : (1 / 2 : ℝ) ^ d ≤ avgW F T a := by
    rw [avgW, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) h1
  calc (1 : ℝ) = 2 ^ d * (1 / 2) ^ d := by rw [← mul_pow]; norm_num
    _ ≤ 2 ^ d * avgW F T a := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Lemma 3**: `∑_{a ∈ Y} W_a ≤ 2^j δ R_e`. -/
lemma sum_Wv_le {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Adm d e F T) (hed : e ≤ d) :
    ∑ a ∈ Yset F T, Wv d F T a ≤ 2 ^ (d - e) * dl F T * R e := by
  have h2 : (2 : ℝ) ^ d = 2 ^ (d - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
  have key : ∑ a ∈ Yset F T, ∑ c, weight (toReal (sect F T c)) a ≤
      ∑ c, ncI (toReal (sect F T c)) * (R e / 2 ^ e) := by
    rw [sum_comm]
    exact sum_le_sum fun c _ =>
      (sum_weight_le_potential _ _).trans (potential_le_ncI (h.2.2.1 c))
  simp only [Wv, avgW, ← mul_sum, ← sum_div]
  rw [dl, h2, ← sum_mul] at *
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc 2 ^ (d - e) * 2 ^ e * ∑ a ∈ Yset F T, ∑ c, weight (toReal (sect F T c)) a
      ≤ 2 ^ (d - e) * 2 ^ e * ((∑ c, ncI (toReal (sect F T c))) * (R e / 2 ^ e)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 ^ (d - e) * ((∑ c, ncI (toReal (sect F T c))) / 2 ^ Fintype.card ι) * R e *
          2 ^ Fintype.card ι := by
        field_simp

/-! ### The base bound `2 V_1 ≤ g - 4` -/

lemma fourier_sect_eq_zero {g : (ι → ℤˣ) → ℤˣ} {A : Finset ι} {c : ι → ℤˣ} {U : Finset ι}
    (hU : ¬ Disjoint U A) : fourier (toReal (sect g A c)) U = 0 := by
  rw [toReal_sect, fourier_comp_glue]
  refine sum_eq_zero fun S hS => absurd ?_ hU
  simp only [mem_filter, mem_univ, true_and] at hS
  rw [← hS]
  exact sdiff_disjoint

lemma base_bound {k : ℕ} (hS : FirstFailure k) (cfg : BadConfig k) :
    2 * Vv (k + 1) 1 ≤ (badG (k + 1) : ℝ) - 4 := by
  have hn : (hitSizes (k+1)).Nonempty := by
    refine ⟨_, Fin cfg.n, _, _, cfg.f, univ, ⟨⟨cfg.deg,cfg.card_rel⟩,cfg.noncanonical⟩, ?_, rfl⟩
    intro T ht _
    rw [inter_univ, ← card_pos, ht]
    omega
  obtain ⟨κ, _, _, f, S, hb, hmeet, hcard⟩ := Nat.sInf_mem hn
  change S.card = badG (k+1) at hcard
  have hf := hb.1.1
  have hadm : Adm (k + 1) (k + 1 - 1) f S := by
    refine ⟨hf, hb.1.2, ?_, hb.2, inverse_of_induction hS.ih⟩
    intro c U hU
    rcases Nat.lt_or_ge (k + 1) U.card with h1 | h1
    · exact degLE_sect_of_degLE hf S c U h1
    · have hUd : U.card = k + 1 := by omega
      by_cases hdis : Disjoint U S
      · rw [fourier_sect_top f hf S c hUd hdis]
        by_contra hne
        obtain ⟨i, hi⟩ := hmeet U hUd hne
        exact disjoint_left.mp hdis (mem_inter.mp hi).1 (mem_inter.mp hi).2
      · exact fourier_sect_eq_zero hdis
  have hY := card_Y_le hadm
  have hYc : (R (k + 1) : ℝ) ≤ ((Yset f S).card : ℝ) + badG (k + 1) := by
    rw [← hcard, ← hb.1.2]
    exact_mod_cast (show (relSet f).card ≤ (Yset f S).card + S.card by
      unfold Yset
      have := card_le_card (show relSet f ⊆ (relSet f \ S) ∪ S from
        fun x hx => by by_cases h : x ∈ S <;> simp [hx,h])
      exact this.trans (card_union_le _ _))
  have hdl := dl_le_one f S
  have hdl0 := dl_nonneg f S
  have hM := Mx_nonneg (k + 1) 1
  have hform := exact_size k hS.one_le
  have hbad := exact_size (k+1) (by omega)
  rw [Nat.add_sub_cancel] at hbad
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    have := hS.one_le
    omega
  have hR : 2 * R k + 2 ≤ R (k + 1) := by omega
  have hR' : (2 : ℝ) * R k + 2 ≤ R (k + 1) := by exact_mod_cast hR
  have h2 : (2 : ℝ) ^ 1 * dl f S * Mx (k + 1) 1 ≤ 2 * Mx (k + 1) 1 := by
    rw [pow_one]
    nlinarith
  rw [Vv, show k + 1 - 1 = k from rfl]
  linarith

/-! ### Terms of degree `e`, the sets `I` and `L` -/

/-- `S` is a term of degree `e` of the restrictions: `e` indices of `Y` whose coefficient
`a_S(ε)` does not vanish identically. -/
def IsTerm (e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) (S : Finset ι) : Prop :=
  S ⊆ Yset F T ∧ S.card = e ∧ ∃ c, fourier (toReal (sect F T c)) S ≠ 0

open Classical in
/-- `I = {a ∈ Y ; W_a ≥ 2}`. -/
noncomputable def Iset (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι :=
  (Yset F T).filter fun a => 2 ≤ Wv d F T a

open Classical in
/-- `L`: the union of the terms of degree `e` disjoint from `I`. -/
noncomputable def Lset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Finset ι :=
  (Yset F T).filter fun a => ∃ S, IsTerm e F T S ∧ Disjoint S (Iset d F T) ∧ a ∈ S

/-- Every term of degree `e` has all its weights at least `5/4`, or meets `I`. -/
def Dich (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Prop :=
  ∀ S, IsTerm e F T S → (∀ a ∈ S, 5 / 4 ≤ Wv d F T a) ∨ (∃ a ∈ S, 2 ≤ Wv d F T a)

lemma mem_Iset {d : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Iset d F T ↔ a ∈ Yset F T ∧ 2 ≤ Wv d F T a := by
  unfold Iset
  rw [mem_filter]

open Classical in
lemma mem_Lset {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} {a : ι} :
    a ∈ Lset d e F T ↔ ∃ S, IsTerm e F T S ∧ Disjoint S (Iset d F T) ∧ a ∈ S := by
  unfold Lset
  rw [mem_filter]
  exact ⟨fun h => h.2, fun ⟨S, hS, hSI, haS⟩ => ⟨hS.1 haS, S, hS, hSI, haS⟩⟩

lemma Iset_subset (d : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Iset d F T ⊆ Yset F T :=
  fun _ ha => (mem_Iset.mp ha).1

lemma Lset_subset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) : Lset d e F T ⊆ Yset F T := by
  intro a ha
  obtain ⟨S, hS, -, haS⟩ := mem_Lset.mp ha
  exact hS.1 haS

lemma disjoint_Lset_Iset (d e : ℕ) (F : (ι → ℤˣ) → ℤˣ) (T : Finset ι) :
    Disjoint (Lset d e F T) (Iset d F T) := by
  rw [disjoint_left]
  intro a ha haI
  obtain ⟨S, -, hSI, haS⟩ := mem_Lset.mp ha
  exact disjoint_left.mp hSI haS haI

lemma Dich.five_fourths {d e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Dich d e F T)
    {a : ι} (ha : a ∈ Lset d e F T) : 5 / 4 ≤ Wv d F T a := by
  obtain ⟨S, hS, hSI, haS⟩ := mem_Lset.mp ha
  rcases h S hS with h1 | ⟨b, hbS, hb⟩
  · exact h1 a haS
  · exact absurd (mem_Iset.mpr ⟨hS.1 hbS, hb⟩) (disjoint_left.mp hSI hbS)

lemma Good.adm' {d j e : ℕ} {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good d j F T)
    (hej : e + j = d) : Adm d e F T := by
  have := h.adm
  rwa [show d - j = e by omega] at this

/-- `R_e = 2 R_{e-1} + 2` in the range of the formula. -/
lemma R_rec {e : ℕ} (he2 : 2 ≤ e) :
    (R e : ℝ) = 2 * R (e - 1) + 2 := by
  have h1 := exact_size e (by omega)
  have h2 := exact_size (e - 1) (by omega)
  have hpow : 2 ^ (e - 1) = 2 * 2 ^ (e - 1 - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have : R e = 2 * R (e - 1) + 2 := by omega
  exact_mod_cast this

/-- `R_e = 3 · 2^{e-1} - 2` in the range of the formula. -/
lemma R_formula {e : ℕ} (he1 : 1 ≤ e) :
    (R e : ℝ) = 3 * 2 ^ (e - 1) - 2 := by
  have h1 := exact_size e he1
  have : ((R e + 2 : ℕ) : ℝ) = ((3 * 2 ^ (e - 1) : ℕ) : ℝ) := by rw [h1]
  push_cast at this
  linarith

/-! ### (14) -/

/-- **(14)**: fixing `I ∪ J` after `T` reduces the degree. -/
lemma step14 {k j e : ℕ} (hej : e + j = k + 1) (he : 2 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j)
    {J : Finset ι} (hJL : J ⊆ Lset (k + 1) e F T)
    (hJ : ∀ S, IsTerm e F T S → Disjoint S (Iset (k + 1) F T) → ¬ Disjoint S J) :
    2 ^ (j + 1) * dl F T * (Vv (k + 1) (j + 1) - Vv (k + 1) j + 1) ≤
      J.card - ∑ a ∈ Lset (k + 1) e F T, (Wv (k + 1) F T a - 1) := by
  set d := k + 1 with hd
  set I := Iset d F T with hI
  set L := Lset d e F T with hL
  have hadm : Adm d e F T := h.adm' hej
  have hadm' : Adm d (d - (j + 1)) F (T ∪ (I ∪ J)) := by
    refine ⟨hadm.1, hadm.2.1, ?_, hadm.2.2.2⟩
    intro c U hU
    rw [sect_union]
    have hg := hadm.2.2.1 c
    rcases Nat.lt_or_ge e U.card with h1 | h1
    · exact degLE_sect_of_degLE hg _ c U h1
    · have hUe : U.card = e := by omega
      by_cases hdis : Disjoint U (I ∪ J)
      · rw [fourier_sect_top (sect F T c) hg (I ∪ J) c hUe hdis]
        by_contra hne
        have hUY : U ⊆ Yset F T := fun a ha =>
          relSet_sect_subset F T c (mem_relSet_of_fourier hne ha)
        exact hJ U ⟨hUY, hUe, c, hne⟩ (disjoint_union_right.mp hdis).1
          (disjoint_union_right.mp hdis).2
      · exact fourier_sect_eq_zero hdis
  have hIY : I ⊆ Yset F T := Iset_subset d F T
  have hLY : L ⊆ Yset F T := Lset_subset d e F T
  have hLI : Disjoint L I := disjoint_Lset_Iset d e F T
  have hJI : Disjoint J I := disjoint_of_subset_left hJL hLI
  have hY' : Yset F (T ∪ (I ∪ J)) = Yset F T \ (I ∪ J) := by
    ext a
    simp only [Yset, mem_sdiff, mem_union]
    tauto
  have hcardY' : ((Yset F (T ∪ (I ∪ J))).card : ℝ) = (Yset F T).card - I.card - J.card := by
    have hsub : I ∪ J ⊆ Yset F T := union_subset hIY (hJL.trans hLY)
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 := card_union_of_disjoint hJI.symm
    rw [hY']
    have h3 : ((Yset F T \ (I ∪ J)).card : ℝ) + (I.card + J.card) = (Yset F T).card := by
      exact_mod_cast h2 ▸ h1
    linarith
  have hdl' : dl F (T ∪ (I ∪ J)) ≤ dl F T := by
    unfold dl
    gcongr with c
    rw [sect_union F T (I ∪ J) c]
    exact ncI_toReal_le (relSet_sect_subset_self _ _ _)
  have hY'le := card_Y_le hadm'
  rw [hcardY'] at hY'le
  have hM' := Mx_nonneg d (j + 1)
  have hchain : ((Yset F T).card : ℝ) - I.card - J.card ≤ 2 ^ (j + 1) * dl F T * Mx d (j + 1) :=
    hY'le.trans (by gcongr)
  have hsumW := sum_Wv_le hadm (by omega : e ≤ d)
  rw [show d - e = j by omega] at hsumW
  have hcardY := h.card_Y hM
  have hW1 : ∀ a ∈ Yset F T, 1 ≤ Wv d F T a := fun a ha => one_le_Wv hadm ha
  have hsplit : ∑ a ∈ I, (Wv d F T a - 1) + ∑ a ∈ L, (Wv d F T a - 1) ≤
      ∑ a ∈ Yset F T, (Wv d F T a - 1) := by
    rw [← sum_union hLI.symm]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hIY hLY)
      (fun a ha _ => by linarith [hW1 a ha])
  have hIc : (I.card : ℝ) ≤ ∑ a ∈ I, (Wv d F T a - 1) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun a ha => by
      have := (mem_Iset.mp ha).2
      push_cast
      linarith
  have hYsum : ∑ a ∈ Yset F T, (Wv d F T a - 1) =
      ∑ a ∈ Yset F T, Wv d F T a - (Yset F T).card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hRe := R_rec he
  have hMv : Mx d j = R e - 1 - Vv d j := by
    rw [Vv, show d - j = e by omega]
    ring
  have hMv' : Mx d (j + 1) = R (e - 1) - 1 - Vv d (j + 1) := by
    rw [Vv, show d - (j + 1) = e - 1 by omega]
    ring
  have hdlpos := h.dl_pos hM
  have h2j : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [hMv] at hcardY
  rw [hMv', h2j] at hchain
  rw [h2j]
  set D := (2 : ℝ) ^ j * dl F T with hD
  set SL := ∑ a ∈ L, (Wv d F T a - 1)
  have e1 : 2 * 2 ^ j * dl F T * (R (e - 1) - 1 - Vv d (j + 1)) =
      2 * D * R (e - 1) - 2 * D - 2 * D * Vv d (j + 1) := by rw [hD]; ring
  have e2 : 2 ^ j * dl F T * (R e - 1 - Vv d j) = D * R e - D - D * Vv d j := by rw [hD]; ring
  have e3 : 2 ^ j * dl F T * R e = D * R e := by rw [hD]
  have e4 : 2 * 2 ^ j * dl F T * (Vv d (j + 1) - Vv d j + 1) =
      2 * D * Vv d (j + 1) - 2 * D * Vv d j + 2 * D := by rw [hD]; ring
  have e5 : D * R e = 2 * D * R (e - 1) + 2 * D := by rw [hRe]; ring
  rw [e1] at hchain
  rw [e2] at hcardY
  rw [e3] at hsumW
  rw [e4]
  linarith

/-! ### (15) -/

lemma sum_sum_glue (T : Finset ι) (G : (ι → ℤˣ) → ℝ) :
    ∑ c, ∑ c', G (glue T c c') = 2 ^ Fintype.card ι * ∑ u, G u := by
  let σ : (ι → ℤˣ) × (ι → ℤˣ) ≃ (ι → ℤˣ) × (ι → ℤˣ) :=
    { toFun := fun p => (glue T p.1 p.2, glue T p.2 p.1)
      invFun := fun p => (glue T p.1 p.2, glue T p.2 p.1)
      left_inv := fun p => by
        ext i <;> by_cases hi : i ∈ T <;> simp [glue, hi]
      right_inv := fun p => by
        ext i <;> by_cases hi : i ∈ T <;> simp [glue, hi] }
  have h1 : ∑ c, ∑ c', G (glue T c c') = ∑ p : (ι → ℤˣ) × (ι → ℤˣ), G (σ p).1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, σ.sum_comp (fun p => G p.1), Fintype.sum_prod_type, sum_comm]
  simp only [sum_const, card_univ, card_cube, nsmul_eq_mul, mul_sum]
  push_cast
  rfl

/-- Restriction monotonicity (6) for the restrictions `F_{T ∪ A}`. -/
lemma sum_weight_sect_le (F : (ι → ℤˣ) → ℤˣ) (T A : Finset ι) {a : ι} (ha : a ∉ A) :
    ∑ c, weight (toReal (sect F T c)) a ≤ ∑ u, weight (toReal (sect F (T ∪ A) u)) a := by
  have h1 : ∀ c, weight (toReal (sect F T c)) a * 2 ^ Fintype.card ι ≤
      ∑ c', weight (toReal (sect F (T ∪ A) (glue T c c'))) a := fun c => by
    have := weight_le_avg_restrict (toReal (sect F T c)) A ha
    convert this using 3 with c'
    rw [← sect_sect]
    rfl
  have h3 := sum_le_sum fun c (_ : c ∈ univ) => h1 c
  rw [sum_sum_glue T (fun u => weight (toReal (sect F (T ∪ A) u)) a), ← sum_mul] at h3
  nlinarith [two_pow_card_pos (ι := ι)]

lemma potential_eq_sum (g : (ι → ℤˣ) → ℤˣ) {Y : Finset ι} (hY : relSet g ⊆ Y) :
    potential (toReal g) = ∑ a ∈ Y, weight (toReal g) a := by
  rw [potential]
  refine (sum_subset (subset_univ Y) fun a _ haY => weight_toReal_of_notMem ?_).symm
  exact fun h => haY (hY h)

/-- The bound on one restriction behind (15). -/
lemma per_restriction_bound {e : ℕ} (he : 2 ≤ e) {F : (ι → ℤˣ) → ℤˣ} {T I L L0 : Finset ι}
    (hL : ∀ U : Finset ι, U.card = e → (∃ c, fourier (toReal (sect F T c)) U ≠ 0) →
      U ⊆ Yset F T → Disjoint U I → U ⊆ L)
    (hL0c : (L0.card : ℝ) ≤ R e - 5) (c : ι → ℤˣ)
    (hg : DegLE (toReal (sect F T c)) e) :
    2 ^ e * (potential (toReal (sect F (T ∪ I) c)) -
      2 / 5 * ∑ a ∈ L \ L0, weight (toReal (sect F (T ∪ I) c)) a) ≤
      (R e - 2) * ncI (toReal (sect F T c)) := by
  set g := sect F T c with hgdef
  set H := sect F (T ∪ I) c with hHdef
  have hHg : H = sect g I c := sect_union F T I c
  have hH : DegLE (toReal H) e := by rw [hHg]; exact degLE_sect_of_degLE hg I c
  have hRe5 : (5 : ℝ) ≤ R e := by
    have := (L0.card).cast_nonneg (α := ℝ)
    linarith
  have hsum0 : 0 ≤ ∑ a ∈ L \ L0, weight (toReal H) a := sum_nonneg fun a _ => weight_nonneg _ _
  rcases (relSet H).eq_empty_or_nonempty with h0 | ⟨y0, hy0⟩
  · have hpot : potential (toReal H) = 0 := by
      rw [potential_eq_sum H (Y := ∅) (by rw [h0]), sum_empty]
    have hw : ∑ a ∈ L \ L0, weight (toReal H) a = 0 :=
      sum_eq_zero fun a _ => weight_toReal_of_notMem (by rw [h0]; exact notMem_empty a)
    rw [hpot, hw]
    have := ncI_nonneg (toReal g)
    nlinarith
  have hncI : ncI (toReal g) = 1 :=
    ncI_toReal_of_mem (relSet_sect_subset_self g I c (hHg ▸ hy0))
  rw [hncI, mul_one]
  by_cases hlow : ∃ y ∈ relSet H, localDeg (toReal H) y < e
  · obtain ⟨y, hy, hly⟩ := hlow
    have := two_unit_gap H he hH hy hly
    nlinarith [pow_pos (two_pos (α := ℝ)) e]
  push Not at hlow
  have hall : ∀ y ∈ relSet H, localDeg (toReal H) y = e := fun y hy =>
    le_antisymm (localDeg_le_of_degLE hH y) (hlow y hy)
  have hpot : (2 : ℝ) ^ e * potential (toReal H) = (relSet H).card := by
    rw [← spot_eq_mul_potential hH, spot_eq_card_relSet H hall]
  have hRL : relSet H ⊆ L := by
    intro y hy
    obtain ⟨U, hyU, hU, hUc⟩ := exists_localDeg_eq ((occurs_toReal_iff H y).mpr hy)
    rw [hall y hy] at hUc
    have hUH : U ⊆ relSet H := fun a ha => mem_relSet_of_fourier hU ha
    have hUY' : U ⊆ Yset F (T ∪ I) := hUH.trans (relSet_sect_subset F (T ∪ I) c)
    have hUI : Disjoint U I := by
      rw [disjoint_left]
      intro a haU haI
      have := hUY' haU
      simp only [Yset, mem_sdiff, mem_union] at this
      exact this.2 (Or.inr haI)
    have hUY : U ⊆ Yset F T := by
      intro a haU
      have := hUY' haU
      simp only [Yset, mem_sdiff, mem_union] at this ⊢
      exact ⟨this.1, fun h => this.2 (Or.inl h)⟩
    have hU' : fourier (toReal g) U ≠ 0 := by
      rwa [hHg, fourier_sect_top g hg I c hUc hUI] at hU
    exact hL U hUc ⟨c, hU'⟩ hUY hUI hyU
  have hw : (2 : ℝ) ^ e * ∑ a ∈ L \ L0, weight (toReal H) a = ((L \ L0) ∩ relSet H).card := by
    have : ∑ a ∈ L \ L0, weight (toReal H) a =
        ∑ a ∈ L \ L0, if a ∈ relSet H then (1 / 2 : ℝ) ^ e else 0 := by
      refine sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · rw [weight_of_occurs ((occurs_toReal_iff H a).mpr ha), hall a ha]
      · exact weight_toReal_of_notMem ha
    rw [this, ← sum_filter, sum_const, filter_mem_eq_inter, nsmul_eq_mul, mul_left_comm,
      ← mul_pow]
    norm_num
  have hcardR : ((relSet H).card : ℝ) ≤ R e := by exact_mod_cast card_relSet_le_R H hH
  have hcap : ((relSet H).card : ℝ) ≤ ((L \ L0) ∩ relSet H).card + L0.card := by
    have : relSet H ⊆ ((L \ L0) ∩ relSet H) ∪ L0 := by
      intro y hy
      by_cases hy0 : y ∈ L0
      · exact mem_union_right _ hy0
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hRL hy, hy0⟩, hy⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have : (2 : ℝ) ^ e * (potential (toReal H) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal H) a) =
      (relSet H).card - 2 / 5 * ((L \ L0) ∩ relSet H).card := by
    rw [← hpot, ← hw]
    ring
  rw [this]
  linarith

/-- **(15)**: `∑_{a ∈ L₀} (W_a - 1) ≤ 2^j δ V_j` for `L₀ ⊆ L` with `|L₀| ≤ R_e - 5`. -/
lemma step15 {k j e : ℕ} (hej : e + j = k + 1) (he : 3 ≤ e)
    {F : (ι → ℤˣ) → ℤˣ} {T : Finset ι} (h : Good (k + 1) j F T) (hM : 0 < Mx (k + 1) j)
    (hD : Dich (k + 1) e F T) {L0 : Finset ι} (hL0 : L0 ⊆ Lset (k + 1) e F T)
    (hL0c : (L0.card : ℝ) ≤ R e - 5) :
    ∑ a ∈ L0, (Wv (k + 1) F T a - 1) ≤ 2 ^ j * dl F T * Vv (k + 1) j := by
  set d := k + 1 with hd
  set I := Iset d F T with hI
  set L := Lset d e F T with hL
  have hadm : Adm d e F T := h.adm' hej
  have hIY : I ⊆ Yset F T := Iset_subset d F T
  have hLY : L ⊆ Yset F T := Lset_subset d e F T
  have hLI : Disjoint L I := disjoint_Lset_Iset d e F T
  have hW1 : ∀ a ∈ Yset F T, 1 ≤ Wv d F T a := fun a ha => one_le_Wv hadm ha
  set coef : ι → ℝ := fun a => (if a ∈ I then 0 else 1) - (if a ∈ L \ L0 then 2 / 5 else 0)
    with hcoef
  have hcoef0 : ∀ a, 0 ≤ coef a := by
    intro a
    simp only [hcoef]
    by_cases haL : a ∈ L \ L0
    · have haI : a ∉ I := disjoint_left.mp hLI (mem_sdiff.mp haL).1
      rw [ite_eq_right haI, ite_eq_left haL]
      norm_num
    · rw [ite_eq_right haL]
      split_ifs <;> norm_num
  -- the averaged bound behind (15)
  set H := fun u => sect F (T ∪ I) u with hH
  have hXW : ∀ a ∈ Yset F T, coef a * Wv d F T a ≤
      coef a * (2 ^ d * ((∑ u, weight (toReal (H u)) a) / 2 ^ Fintype.card ι)) := by
    intro a ha
    by_cases haI : a ∈ I
    · have haL : a ∉ L \ L0 := fun h' => disjoint_left.mp hLI (mem_sdiff.mp h').1 haI
      simp only [hcoef, ite_eq_left haI, ite_eq_right haL, sub_zero, zero_mul, le_refl]
    · refine mul_le_mul_of_nonneg_left ?_ (hcoef0 a)
      rw [Wv, avgW]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right (sum_weight_sect_le F T I haI) (by positivity)
  have hrow : ∀ u, ∑ a ∈ Yset F T, coef a * weight (toReal (H u)) a =
      potential (toReal (H u)) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a := by
    intro u
    have hR : relSet (H u) ⊆ Yset F T \ I := by
      intro a ha
      have := relSet_sect_subset F (T ∪ I) u ha
      simp only [Yset, mem_sdiff, mem_union] at this ⊢
      exact ⟨⟨this.1, fun h' => this.2 (Or.inl h')⟩, fun h' => this.2 (Or.inr h')⟩
    rw [potential_eq_sum (H u) hR]
    have h1 : ∑ a ∈ Yset F T \ I, weight (toReal (H u)) a =
        ∑ a ∈ Yset F T, (if a ∈ I then 0 else 1) * weight (toReal (H u)) a := by
      simp only [ite_mul, zero_mul, one_mul]
      rw [sum_ite, sum_const_zero, zero_add]
      congr 1
      ext a
      simp [mem_sdiff, mem_filter]
    have h2 : ∑ a ∈ L \ L0, weight (toReal (H u)) a =
        ∑ a ∈ Yset F T, (if a ∈ L \ L0 then 1 else 0) * weight (toReal (H u)) a := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_filter]
      exact ⟨fun h' => ⟨hLY (mem_sdiff.mp h').1, h'⟩, fun h' => h'.2⟩
    rw [h1, h2, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hcoef]
    split_ifs <;> ring
  have hper : ∀ u, 2 ^ e * (potential (toReal (H u)) -
      2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) ≤ (R e - 2) * ncI (toReal (sect F T u)) :=
    fun u => per_restriction_bound (by omega) (fun U hUc ⟨c, hc⟩ hUY hUI => fun a haU =>
      mem_Lset.mpr ⟨U, ⟨hUY, hUc, c, hc⟩, hUI, haU⟩) hL0c u (hadm.2.2.1 u)
  have hkey : ∑ a ∈ Yset F T, coef a * Wv d F T a ≤ 2 ^ j * dl F T * (R e - 2) := by
    refine (sum_le_sum hXW).trans ?_
    have h2 : (2 : ℝ) ^ d = 2 ^ j * 2 ^ e := by rw [← pow_add]; congr 1; omega
    have hsum : ∑ a ∈ Yset F T, coef a * (2 ^ d * ((∑ u, weight (toReal (H u)) a) /
        2 ^ Fintype.card ι)) = 2 ^ j / 2 ^ Fintype.card ι * ∑ u, 2 ^ e *
          (potential (toReal (H u)) - 2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) := by
      have hr : ∀ u, 2 ^ e * (potential (toReal (H u)) -
          2 / 5 * ∑ a ∈ L \ L0, weight (toReal (H u)) a) =
          ∑ a ∈ Yset F T, 2 ^ e * (coef a * weight (toReal (H u)) a) := fun u => by
        rw [← hrow u, mul_sum]
      simp_rw [hr]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, ← mul_sum, h2]
      ring
    rw [hsum, dl]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hper u) (by positivity)).trans
      (le_of_eq ?_)
    rw [← mul_sum]
    ring
  have hpt : ∀ a ∈ Yset F T, 2 + 2 * (if a ∈ L0 then Wv d F T a - 1 else 0) ≤
      coef a * Wv d F T a + Wv d F T a := by
    intro a ha
    have hW := hW1 a ha
    simp only [hcoef]
    by_cases haI : a ∈ I
    · have haL : a ∉ L := fun h' => disjoint_left.mp hLI h' haI
      have haL0 : a ∉ L0 := fun h' => haL (hL0 h')
      have haLL : a ∉ L \ L0 := fun h' => haL (mem_sdiff.mp h').1
      rw [ite_eq_left haI, ite_eq_right haLL, ite_eq_right haL0]
      have := (mem_Iset.mp haI).2
      linarith
    · rw [ite_eq_right haI]
      by_cases haL0 : a ∈ L0
      · have haLL : a ∉ L \ L0 := fun h' => (mem_sdiff.mp h').2 haL0
        rw [ite_eq_right haLL, ite_eq_left haL0]
        linarith
      · rw [ite_eq_right haL0]
        by_cases haL : a ∈ L
        · rw [ite_eq_left (mem_sdiff.mpr ⟨haL, haL0⟩)]
          have := hD.five_fourths haL
          linarith
        · rw [ite_eq_right (fun h' => haL (mem_sdiff.mp h').1)]
          linarith
  have hsumW := sum_Wv_le hadm (by omega : e ≤ d)
  rw [show d - e = j by omega] at hsumW
  have hcardY := h.card_Y hM
  have hL0Y : L0 ⊆ Yset F T := hL0.trans hLY
  have hlhs : ∑ a ∈ Yset F T, (2 + 2 * (if a ∈ L0 then Wv d F T a - 1 else 0)) =
      2 * (Yset F T).card + 2 * ∑ a ∈ L0, (Wv d F T a - 1) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.mpr hL0Y]
    ring
  have htot := sum_le_sum hpt
  rw [hlhs, sum_add_distrib] at htot
  rw [Vv, show d - j = e by omega]
  nlinarith

#print axioms base_bound
#print axioms step14
#print axioms step15

end Hit
end MaximalRelevantVariables.Uniqueness

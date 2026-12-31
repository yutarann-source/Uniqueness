module
public import AffineBinders
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open MaximalRelevantVariables.Sec6 NumericCore
variable {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ}
  {c k : ℕ} (P : Partition f c (2^c)) {r : ℝ}

def outsideD := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z

def rowCount (j : Fin (2^c)) :=
  ((relSet f \ P.Z).filter fun y => ∃ x ∈ P.A j, deriv y (toReal f) x ≠ 0).card

lemma row_column_total :
    ∑ y ∈ relSet f \ P.Z, (depCount P y : ℝ) = ∑ j, (rowCount P j : ℝ) := by
  simp only [depCount,rowCount,card_filter,Nat.cast_sum]
  rw [sum_comm]

lemma derivative_columns {L : Type*} {lab : κ → L} (h : L8.Labelled P lab) :
    ∑ y ∈ outsideD P, depCount P y =
      ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card := by
  rw [← sum_card_idxSet]
  apply sum_congr rfl
  intro y hy
  obtain ⟨hu,hz⟩ := mem_sdiff.mp hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  unfold depCount idxSet
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  rw [← L8.mem_Iset P,outside_incidence h ⟨i,(L8.mem_Iset P).mpr hi⟩ hz]
  constructor
  · rintro ⟨x,hx,he⟩
    have hh := flip_mem_hull_iff (P.flat j).1
      (show y ∉ eqIdx (P.A j) from fun he => hz (mem_biUnion.mpr ⟨j,mem_univ _,he⟩)) (x := x)
    rw [(P.flat j).2] at hh
    exact ⟨x,hx,hh.mpr hx,(deriv_ne_zero_iff_flip f y x).mp he⟩
  · rintro ⟨x,hx,_,he⟩
    exact ⟨x,hx,(deriv_ne_zero_iff_flip f y x).mpr he⟩

variable (hf : DegLE (toReal f) (k+1)) (hr : 0 < r)
  (hi : ∀ y ∈ relSet f, r ≤ 2^k * infl f y)
include hf hr hi

/-- Equation (65) for arbitrary J, also valid for the empty set. -/
theorem spectral_J (J : Finset κ) (hj : J ⊆ relSet f \ P.Z) :
    let b := J.card / (2:ℝ)^k
    b * (2:ℝ)^(r*b) ≤ 2 * (∑ y ∈ J, (depCount P y : ℝ)) / 2^c := by
  have H := column_bound k c hr one_pos J (colDeg f P.Z) (depCount P) (infl f)
    (fun y hy => hi y (mem_sdiff.mp (hj hy)).1)
    (fun y hy => one_le_colDeg (mem_sdiff.mp (hj hy)).1 (mem_sdiff.mp (hj hy)).2)
    (fun y hy => by exact_mod_cast colDeg_bound P hf (mem_sdiff.mp (hj hy)).1 (mem_sdiff.mp (hj hy)).2)
    (sum_infl_div_colDeg_le P.Z J (fun _ hy => (mem_sdiff.mp (hj hy)).2))
  rw [mul_one,pow_succ,mul_div_assoc] at H
  dsimp only
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  calc
    _ = J.card * (2:ℝ)^(r * (J.card / (2:ℝ)^k)) * 2^c := by field_simp
    _ ≤ _ := H
    _ = _ := by ring

theorem spectral_b {L : Type*} {lab : κ → L} (h : L8.Labelled P lab) {u : ℕ}
    (hu : ∀ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card ≤ u) :
    let b := (outsideD P).card / (2:ℝ)^k
    b * (2:ℝ)^(r*b) ≤ 2 * u := by
  have sub : outsideD P ⊆ relSet f \ P.Z := by
    intro y hy
    obtain ⟨hu',hz⟩ := mem_sdiff.mp hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu'
    rw [← rel_toReal]
    exact mem_sdiff.mpr ⟨rel_deriv_subset _ _ hj,hz⟩
  have hsum : ∑ y ∈ outsideD P, depCount P y ≤ 2^c*u := by
    rw [derivative_columns P h]
    simpa using sum_le_sum (s := univ) (fun j _ => hu j)
  have he : ∑ y ∈ outsideD P, (depCount P y : ℝ) ≤ (2:ℝ)^c*u := by exact_mod_cast hsum
  refine (spectral_J P hf hr hi _ sub).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem spectral_a {s : ℕ} (hcs : c+s=k)
    (hn : (relSet f).card + 2 = 3*2^k) :
    let a := 3 - 2 / (2:ℝ)^s
    a * (2:ℝ)^(r*a) / 2 ≤ (∑ j, (rowCount P j : ℝ)) / 2^c := by
  let C := relSet f \ P.Z
  have hZ := P.card_Z_le
  have hC : 3*2^k ≤ C.card + 2*2^c := by
    have h1 := card_le_card (show relSet f ⊆ C ∪ P.Z by unfold C; grind)
    have h3 := card_union_le C P.Z
    unfold C at h1 h3
    have h2 : 1 ≤ 2^c := Nat.one_le_two_pow
    unfold C
    omega
  have hc : (3:ℝ)*2^k ≤ C.card + 2*2^c := by exact_mod_cast hC
  have hp : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have ha : 0 ≤ 3 - 2 / (2:ℝ)^s := sub_nonneg.mpr (by rw [div_le_iff₀ (by positivity)];linarith)
  have hle : 3 - 2 / (2:ℝ)^s ≤ C.card / (2:ℝ)^k := by
    rw [le_div_iff₀ (by positivity),sub_mul,show (2:ℝ)/2^s*2^k = 2*2^c by
      rw [← hcs,pow_add]; field_simp]
    linarith
  have h1 := (mul_two_rpow_mono ha hle hr.le).trans (spectral_J P hf hr hi C Subset.rfl)
  unfold C at h1
  rw [row_column_total P,mul_div_assoc] at h1
  dsimp only
  linarith

end MaximalRelevantVariables.Uniqueness


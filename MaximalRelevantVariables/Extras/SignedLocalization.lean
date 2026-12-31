module
public import SignedCell
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lemma 2A, extending BlockFlat.degLE_indicator_mul to simultaneous pins. -/
theorem signed_localization (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (hf : DegLE (toReal f) d)
    (C : SignedCell ι) {S : Finset ι} (hS : S.card + C.T.card = d)
    (hS0 : 0 < S.card) (hSF : Disjoint S C.T)
    (hr : ∀ i ∈ C.T, ∀ j ∈ S, C.ref i ≠ some j)
    (hSrel : ∀ j ∈ S, ∀ x, x ∉ cellPoints C → f (flip j x) = f x)
    {lam : ℝ} (hlam : lam ≠ 0)
    (htop : ∀ U : Finset ι, Disjoint U S → fourier (toReal f) (S ∪ U) = lam * fourier (cellNorm C) U) :
    DegLE (fun x => if x ∈ cellPoints C then toReal f x else 0) d := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (ι → ℤˣ) → ℝ, φ = fun x => if x ∈ cellPoints C then toReal f x else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (ι → ℤˣ) → ℝ, ρ = fun x => if x ∈ cellPoints C then 0 else toReal f x :=
    ⟨_, rfl⟩
  rw [← hφ, show d = C.T.card + S.card by omega]
  have hφ0 : ∀ x, x ∉ cellPoints C → φ x = 0 := fun x hx => by simp [hφ, hx]
  have hSne : S.Nonempty := card_pos.mp hS0
  have huS : DependsOn (cellNorm C) Sᶜ := by
    intro x y he
    refine prod_congr rfl fun i hi => ?_
    have hi' := he i (mem_compl.mpr (disjoint_right.mp hSF hi))
    have ht : targetSign C i x = targetSign C i y := by
      unfold targetSign
      cases h : C.ref i with
      | none => rfl
      | some j => simp [he j (mem_compl.mpr fun hj => hr i hi j hj h)]
    rw [cellFactor,cellFactor,ht,hi']
  have hρ0 : ∀ U : Finset ι, ¬ Disjoint U S → fourier ρ U = 0 := fun U hU => by
    obtain ⟨j, hjU, hjS⟩ := not_disjoint_iff.mp hU
    have hmem : ∀ x, flip j x ∈ cellPoints C ↔ x ∈ cellPoints C := fun x => by
      have he := huS (flip j x) x (fun k hk => by
        have hne : k ≠ j := fun he => mem_compl.mp hk (he.symm ▸ hjS)
        simp [flip,hne])
      have h := cell_square C (flip j x)
      rw [he,cell_square] at h
      by_cases hx : x ∈ cellPoints C <;> by_cases hy : flip j x ∈ cellPoints C <;>
        simp [hx,hy] at h ⊢
    refine cell_flip_zero (fun x => ?_) hjU
    by_cases hx : x ∈ cellPoints C
    · simp [hρ, hx, (hmem x).mpr hx]
    · simp [hρ, hx, (hmem x).not.mpr hx, toReal, hSrel j hjS x hx]
  have hsplit : ∀ U, fourier (toReal f) U = fourier φ U + fourier ρ U := fun U => by
    rw [← fourier_add]
    congr 1
    funext x
    by_cases hx : x ∈ cellPoints C <;> simp [hφ, hρ, hx]
  have hcoefφ : ∀ V, V ⊆ S → V.Nonempty → ∀ x, coefIn S V φ x = coefIn S V (toReal f) x :=
    fun V hV hV0 => coefIn_congr fun W _ => by
      obtain ⟨i, hi⟩ := hV0
      rw [hsplit, hρ0 _ (not_disjoint_iff.mpr ⟨i, mem_union_left W hi, hV hi⟩), add_zero]
  have hPdep : DependsOn (cellParam C φ) (C.Tᶜ) := param_free C φ
  have hφP : ∀ V, V ⊆ S → ∀ x, coefIn S V φ x = cellNorm C x * coefIn S V (cellParam C φ) x :=
    fun V hV x => by rw [coefIn_congr_fun (factor_cell C hφ0), coefIn_mul_left hV huS]
  have hdegV : ∀ V, V ⊆ S → V.Nonempty →
      DegLE (coefIn S V (cellParam C φ)) (S.card - V.card) := fun V hV hV0 => by
    have hVS := card_le_card hV
    refine (signed_cell_degree_iff C (hPdep.coefIn S V) _).mp ?_
    exact ((hf.coefIn S hV).congr fun x => by rw [← hcoefφ V hV hV0, hφP V hV]).mono
      (by omega)
  have hPS : ∀ x, coefIn S S (cellParam C φ) x = lam := fun x => by
    have h1 : coefIn S S (toReal f) (cellLift C x) = lam * cellNorm C (cellLift C x) := by
      rw [← coefIn_empty_of_dependsOn huS, coefIn, coefIn, mul_sum]
      exact sum_congr rfl fun W hW => by rw [htop W (mem_filter.mp hW).2, empty_union]; ring
    have hu : cellNorm C (cellLift C x) ≠ 0 := fun h => by
      have h2 := cell_square C (cellLift C x)
      rw [ite_eq_left (lift_cell C x), h] at h2
      norm_num at h2
    rw [← hcoefφ S subset_rfl hSne, hφP S subset_rfl] at h1
    rw [← (hPdep.coefIn S S) _ _ fun r hr => lift_free C x hr]
    exact mul_left_cancel₀ hu (h1.trans (mul_comm _ _))
  have hP2 : ∀ x, cellParam C φ x * cellParam C φ x = 1 := fun x => by
    have h1 := toReal_sq f (cellLift C x)
    have h2 := cell_square C (cellLift C x)
    rw [ite_eq_left (lift_cell C x)] at h2
    have h3 : cellParam C φ x = toReal f (cellLift C x) * cellNorm C (cellLift C x) := by
      simp [cellParam, hφ, lift_cell C x]
    rw [h3]
    linear_combination cellNorm C (cellLift C x) ^ 2 * h1 + h2
  obtain ⟨Q, hQ⟩ : ∃ Q : (ι → ℤˣ) → ℝ,
      ∀ x, Q x = ∑ V ∈ S.powerset.erase ∅, chi V x * coefIn S V (cellParam C φ) x :=
    ⟨_, fun _ => rfl⟩
  have hPQ : ∀ x, cellParam C φ x = coefIn S ∅ (cellParam C φ) x + Q x := fun x => by
    rw [hQ, coefIn_expansion S (cellParam C φ) x, ← add_sum_erase _ _ (empty_mem_powerset S),
      chi_empty, one_mul]
  have hQdeg : DegLE Q S.card := by
    have h : ∀ V ∈ S.powerset.erase ∅,
        DegLE (fun x => chi V x * coefIn S V (cellParam C φ) x) S.card := fun V hV => by
      obtain ⟨hV0, hV⟩ := mem_erase.mp hV
      have hVS := mem_powerset.mp hV
      have := card_le_card hVS
      exact ((degLE_chi V).mul (hdegV V hVS (nonempty_iff_ne_empty.mpr hV0))).mono (by omega)
    exact (DegLE.sum h).congr fun x => (hQ x).symm
  have hP₀dep : DependsOn (coefIn S ∅ (cellParam C φ)) Sᶜ := dependsOn_coefIn S ∅ _
  have hQS : ∀ x, coefIn S S Q x = lam := fun x => by
    have h := coefIn_congr_fun (S := S) (V := S) hPQ x
    rw [coefIn_add, coefIn_eq_zero_of_dependsOn hP₀dep subset_rfl hSne, zero_add, hPS] at h
    exact h.symm
  have hkey : ∀ x, coefIn S ∅ (cellParam C φ) x * (2 * lam) +
      coefIn S S (fun y => Q y * Q y) x = 0 := fun x => by
    have h1 : ∀ y, (1 : ℝ) = coefIn S ∅ (cellParam C φ) y * coefIn S ∅ (cellParam C φ) y +
        coefIn S ∅ (cellParam C φ) y * (2 * Q y) + Q y * Q y := fun y => by
      have h := hP2 y
      rw [hPQ y] at h
      linear_combination -h
    have h2 := coefIn_congr_fun (S := S) (V := S) h1 x
    rw [coefIn_add, coefIn_add, coefIn_mul_left subset_rfl hP₀dep,
      coefIn_mul_left subset_rfl hP₀dep, coefIn_const_mul, hQS,
      coefIn_eq_zero_of_dependsOn hP₀dep subset_rfl hSne,
      coefIn_eq_zero_of_dependsOn (h := fun _ => (1 : ℝ)) (fun _ _ _ => rfl) subset_rfl hSne]
      at h2
    linear_combination -h2
  have hP₀deg : DegLE (coefIn S ∅ (cellParam C φ)) S.card := by
    have h := ((hQdeg.mul hQdeg).coefIn S subset_rfl).const_mul (-(2 * lam)⁻¹)
    rw [show S.card + S.card - S.card = S.card by omega] at h
    have h2 : (2 * lam)⁻¹ * (2 * lam) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero hlam)
    exact h.congr fun x => by
      linear_combination (-(2 * lam)⁻¹) * hkey x + coefIn S ∅ (cellParam C φ) x * h2
  refine ((signed_cell_degree_iff C hPdep S.card).mpr
    ((hP₀deg.add hQdeg).congr fun x => (hPQ x).symm)).congr fun x => (factor_cell C hφ0 x).symm

end MaximalRelevantVariables.Uniqueness


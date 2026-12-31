module
public import MaximalRelevantVariables.BadParameters
public import MaximalRelevantVariables.Lemma8
/-! Lemma 8 for the restricted minimizer. The lift with deficit two is bad. -/
@[expose] public section
set_option linter.unusedSectionVars false
namespace MaximalRelevantVariables.Uniqueness

def hitSizes (d : ℕ) : Set ℕ :=
  {g | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : (ι → ℤˣ) → ℤˣ)
    (S : Finset ι), Bad d f ∧ MeetsDegTerms f d S ∧ S.card = g}

noncomputable def badG (d : ℕ) : ℕ := sInf (hitSizes d)

lemma badG_le {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℤˣ) → ℤˣ} (hb : Bad d f) {S : Finset ι} (hs : MeetsDegTerms f d S) :
    badG d ≤ S.card :=
  Nat.sInf_le (s := hitSizes d) ⟨ι, _, _, f, S, hb, hs, rfl⟩

end MaximalRelevantVariables.Uniqueness

namespace MaximalRelevantVariables.Uniqueness.Energy
open Finset
open MaximalRelevantVariables.L8 hiding Hyp agree_of_eq pair_subset_rel
/-- The hypotheses of Lemma 8. -/
structure Hyp {k : ℕ} (cfg : BadConfig k) {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℤˣ) → ℤˣ} (P : Partition f cfg.cval (2 ^ cfg.cval)) {L : Type*} (lab : κ → L) :
    Prop where
  setting : FirstFailure k
  hbad : Bad (k+1) f
  hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i
  hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv cfg.i (toReal cfg.f))).card
  hL : Labelled P lab

section Main

variable {k : ℕ} {cfg : BadConfig k} {κ : Type} [Fintype κ] [DecidableEq κ]
  {f : (κ → ℤˣ) → ℤˣ} {P : Partition f cfg.cval (2 ^ cfg.cval)} {L : Type*} {lab : κ → L}

lemma Hyp.two_le_k (H : Hyp cfg P lab) : 2 ≤ k := by
  have h1 := (BadConfig.params cfg H.setting).1
  have h2 := cfg.cval_add_sval
  omega

lemma pair_subset_rel {a b : κ} (h : Common P a b) (j : Fin (2 ^ cfg.cval)) :
    ({a, b} : Finset κ) ⊆ rel (deriv (P.idx j) (toReal f)) := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | h'
  · exact L8.mem_rel_of_linked P j h.1 (h.2 j)
  · rw [Finset.mem_singleton.mp h']
    exact L8.mem_rel_of_linked P j h.1.symm (h.2 j).symm

/-- Restricting the coordinates of two distinct common pairs lowers the local degree of `i_j`. -/
lemma Hyp.restrict (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') (hne : ({a, b} : Finset κ) ≠ {a', b'}) (j : Fin (2 ^ cfg.cval))
    {α xs : κ → ℤˣ} (hxs : xs ∈ supp (deriv (P.idx j) (toReal f)))
    (hagr : ∀ t ∈ ({a, b} ∪ {a', b'} : Finset κ), xs t = α t) :
    P.idx j ∈ relSet (fun x => f (glue ({a, b} ∪ {a', b'}) α x)) ∧
      localDeg (toReal (fun x => f (glue ({a, b} ∪ {a', b'}) α x))) (P.idx j) + 2 ≤ k + 1 := by
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  set D := deriv (P.idx j) (toReal f) with hD
  have hJ0R : J0 ⊆ rel D := Finset.union_subset (pair_subset_rel h1 j) (pair_subset_rel h2 j)
  have hiJ0 : P.idx j ∉ J0 := fun h => idx_notMem_rel P j (hJ0R h)
  have hderiv : deriv (P.idx j) (toReal (fun x => f (glue J0 α x))) =
      fun x => D (glue J0 α x) :=
    deriv_comp_glue hiJ0 (toReal f) α
  refine ⟨?_, ?_⟩
  · rw [mem_relSet, isRel_iff_exists_deriv, hderiv]
    refine ⟨xs, ?_⟩
    show D (glue J0 α xs) ≠ 0
    rw [glue_eq_self_of_agree hagr]
    exact mem_supp.mp hxs
  · obtain ⟨x₀, hx₀⟩ := supp_nonempty P j
    have hDk : DegLE D k := by
      have := H.hbad.1.1.deriv (P.idx j)
      simpa using this
    have hσ : ∀ a b : κ, Common P a b → ∀ x, D x * chi {a, b} x = chi {a, b} x₀ * D x := by
      intro a b hab x
      by_cases hx : D x = 0
      · rw [hx, zero_mul, mul_zero]
      · rw [chi_pair_const hab.1 ((linked_A_iff P j).mp (hab.2 j)) (mem_supp.mpr hx) hx₀,
          mul_comm]
    have hsq : ∀ a b : κ, (chi {a, b} x₀) ^ 2 = 1 := fun a b => by rw [sq, chi_mul_self]
    have hdeg2 := degLE_comp_glue_two hDk (Finset.card_pair h1.1) (Finset.card_pair h2.1) hne
      (hσ a b h1) (hσ a' b' h2) (hsq a b) (hsq a' b') α
    have hk := H.two_le_k
    have hloc : localDeg (toReal (fun x => f (glue J0 α x))) (P.idx j) ≤ k - 1 := by
      refine localDeg_le fun S hiS hS => ?_
      have h' : fourier (fun x => D (glue J0 α x)) (S.erase (P.idx j)) ≠ 0 := by
        rw [← hderiv, fourier_deriv_erase _ _ hiS]
        exact hS
      by_contra hlt
      exact h' (hdeg2 _ (by rw [Finset.card_erase_of_mem hiS]; omega))
    omega

/-- Two distinct common pairs force `|J₀| = 4` and equality in (12) for every restriction. -/
lemma Hyp.two_pairs (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') (hne : ({a, b} : Finset κ) ≠ {a', b'}) :
    ({a, b} ∪ {a', b'} : Finset κ).card = 4 ∧
      ∀ α, spot (k + 1) (toReal (fun x => f (glue ({a, b} ∪ {a', b'}) α x))) + 4 =
        R (k + 1) := by
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  have hall : ∀ α, spot (k + 1) (toReal (fun x => f (glue J0 α x))) + 4 ≤ R (k + 1) := by
    intro α
    obtain ⟨j, hj⟩ := P.cover α
    set S := supp (deriv (P.idx j) (toReal f)) with hSdef
    have hαS : α ∈ hull S := by
      rw [← P.eq_hull j]
      exact hj
    have hneg : ∀ x ∈ S, (fun t => -x t) ∈ S := fun x hx =>
      neg_mem_supp_deriv H.hbad.1.1 H.hbad.1.2 (P.idx j) hx
    have hl1 : Linked S a b := (linked_A_iff P j).mp (h1.2 j)
    have hl2 : Linked S a' b' := (linked_A_iff P j).mp (h2.2 j)
    have hag : ∃ xs ∈ S, ∀ t ∈ J0, xs t = α t := by
      by_cases hl : Linked S a a'
      · obtain ⟨xs, hxs, hxa⟩ := exists_agree_one (supp_nonempty P j) hneg a (α a)
        refine ⟨xs, hxs, fun t ht => ?_⟩
        have hat : Linked S a t := by
          rcases Finset.mem_union.mp ht with h | h
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact linked_refl S _
            · rw [Finset.mem_singleton.mp h]
              exact hl1
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact hl
            · rw [Finset.mem_singleton.mp h]
              exact hl.trans hl2
        exact L8.agree_of_eq (mem_hull.mp hαS a t hat xs hxs).symm hxa
      · obtain ⟨xs, hxs, hxa, hxa'⟩ := exists_agree_of_not_linked hneg hl (α a) (α a')
        refine ⟨xs, hxs, fun t ht => ?_⟩
        rcases Finset.mem_union.mp ht with h | h
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact hxa
          · rw [Finset.mem_singleton.mp h]
            exact L8.agree_of_eq (mem_hull.mp hαS a b hl1 xs hxs).symm hxa
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact hxa'
          · rw [Finset.mem_singleton.mp h]
            exact L8.agree_of_eq (mem_hull.mp hαS a' b' hl2 xs hxs).symm hxa'
    obtain ⟨xs, hxs, hagr⟩ := hag
    obtain ⟨hrel, hloc⟩ := H.restrict h1 h2 hne j hxs hagr
    have h := lemma3_bound _ (degLE_comp_glue H.hbad.1.1 J0 α) hrel (t := 2) (by norm_num) hloc
    norm_num at h
    exact h
  have hcard : J0.card ≤ 4 := (Finset.card_union_le _ _).trans
    (by rw [Finset.card_pair h1.1, Finset.card_pair h2.1])
  obtain ⟨hle, heq⟩ := av_bound H.hbad.1.1 H.hbad.1.2 J0 4 hall
  exact ⟨le_antisymm hcard hle, heq hcard⟩

/-- **Uniqueness of the common pair**: two common pairs coincide. -/
theorem Hyp.common_unique (H : Hyp cfg P lab) {a b a' b' : κ} (h1 : Common P a b)
    (h2 : Common P a' b') : ({a, b} : Finset κ) = {a', b'} := by
  by_contra hne
  obtain ⟨h4, hspot⟩ := H.two_pairs h1 h2 hne
  set J0 : Finset κ := {a, b} ∪ {a', b'} with hJ0
  have hdisj : Disjoint ({a, b} : Finset κ) {a', b'} := by
    rw [← Finset.card_union_eq_card_add_card, ← hJ0, h4, Finset.card_pair h1.1,
      Finset.card_pair h2.1]
  have haa' : a ≠ a' := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _)
    (by rw [h]; exact Finset.mem_insert_self a' _)
  have hnl : ∀ j, ¬ Linked (P.A j) a a' := by
    intro j hl
    have hc : Common P a a' := H.hL.common_of_U (CI_subset_U P ((mem_CI P).mpr ⟨b, h1⟩))
      (CI_subset_U P ((mem_CI P).mpr ⟨b', h2⟩)) haa' hl
    have hne' : ({a, b} : Finset κ) ≠ {a, a'} := by
      intro h
      have hb : b ∈ ({a, a'} : Finset κ) := by
        rw [← h]
        simp
      rcases Finset.mem_insert.mp hb with h' | h'
      · exact h1.1 h'.symm
      · have hba' : b = a' := Finset.mem_singleton.mp h'
        exact Finset.disjoint_left.mp hdisj (show b ∈ ({a, b} : Finset κ) by simp)
          (show b ∈ ({a', b'} : Finset κ) by rw [hba']; simp)
    have h3 := (H.two_pairs h1 hc hne').1
    have h5 : ({a, b} ∪ {a, a'} : Finset κ).card ≤ 3 := by
      have : ({a, b} ∪ {a, a'} : Finset κ) = {a, b, a'} := by
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [this]
      exact Finset.card_le_three
    omega
  let j₀ : Fin (2 ^ cfg.cval) := ⟨0, by positivity⟩
  set D := deriv (P.idx j₀) (toReal f) with hD
  obtain ⟨x₀, hx₀⟩ := supp_nonempty P j₀
  have hl₁ : Linked (supp D) a b := (linked_A_iff P j₀).mp (h1.2 j₀)
  have hl₂ : Linked (supp D) a' b' := (linked_A_iff P j₀).mp (h2.2 j₀)
  have hnl₀ : ¬ Linked (supp D) a a' := fun h => hnl j₀ ((linked_A_iff P j₀).mpr h)
  set M₀ := univ.filter fun α : κ → ℤˣ =>
    α a * α b = x₀ a * x₀ b ∧ α a' * α b' = x₀ a' * x₀ b' with hM₀
  have hM₀card : (M₀.card : ℝ) * 4 = 2 ^ Fintype.card κ :=
    card_filter_two_pairs h1.1 h2.1 hne _ _
  have hJa : a ∈ J0 := by simp [hJ0]
  have hJb : b ∈ J0 := by simp [hJ0]
  have hJa' : a' ∈ J0 := by simp [hJ0]
  have hJb' : b' ∈ J0 := by simp [hJ0]
  have hglue0 : ∀ α ∉ M₀, ∀ x, D (glue J0 α x) = 0 := by
    intro α hα x
    by_contra hx
    have hxs := mem_supp.mpr hx
    apply hα
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have := hl₁ _ hxs x₀ hx₀
      simpa only [glue, hJa, hJb, ite_true] using this
    · have := hl₂ _ hxs x₀ hx₀
      simpa only [glue, hJa', hJb', ite_true] using this
  set E : (κ → ℤˣ) → ℝ := fun α => ∑ x, D (glue J0 α x) ^ 2 with hE
  have hEsum : ∑ α ∈ M₀, E α = 2 ^ Fintype.card κ * ∑ z, D z ^ 2 := by
    rw [← sum_sum_glue (fun z => D z ^ 2) J0]
    refine Finset.sum_subset (Finset.subset_univ M₀) fun α _ hα => ?_
    exact Finset.sum_eq_zero fun x _ => by rw [hglue0 α hα x]; ring
  obtain ⟨α, hαM, hαmin⟩ := Finset.exists_min_image M₀ E ⟨x₀, by simp [hM₀]⟩
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hmin : (M₀.card : ℝ) * E α ≤ 2 ^ Fintype.card κ * ∑ z, D z ^ 2 := by
    rw [← hEsum]
    calc (M₀.card : ℝ) * E α = ∑ _β ∈ M₀, E α := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ β ∈ M₀, E β := Finset.sum_le_sum fun β hβ => hαmin β hβ
  have hEα : E α ≤ 4 * ∑ z, D z ^ 2 := by
    have h5 : (2 : ℝ) ^ Fintype.card κ * E α ≤ 2 ^ Fintype.card κ * (4 * ∑ z, D z ^ 2) := by
      calc (2 : ℝ) ^ Fintype.card κ * E α = 4 * (M₀.card * E α) := by
            rw [← hM₀card]
            ring
        _ ≤ 4 * (2 ^ Fintype.card κ * ∑ z, D z ^ 2) := by linarith
        _ = 2 ^ Fintype.card κ * (4 * ∑ z, D z ^ 2) := by ring
    exact le_of_mul_le_mul_left h5 hpos
  have hαM' := (Finset.mem_filter.mp hαM).2
  obtain ⟨xs, hxs, hxa, hxa'⟩ := exists_agree_of_not_linked
    (fun x hx => neg_mem_supp_deriv H.hbad.1.1 H.hbad.1.2 (P.idx j₀) hx) hnl₀ (α a) (α a')
  have hagr : ∀ t ∈ J0, xs t = α t := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact hxa
      · rw [Finset.mem_singleton.mp h]
        exact L8.agree_of_eq ((hl₁ xs hxs x₀ hx₀).trans hαM'.1.symm) hxa
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact hxa'
      · rw [Finset.mem_singleton.mp h]
        exact L8.agree_of_eq ((hl₂ xs hxs x₀ hx₀).trans hαM'.2.symm) hxa'
  obtain ⟨hrelα, hloc⟩ := H.restrict h1 h2 hne j₀ hxs hagr
  have heq : spot (k + 1) (toReal (fun x => f (glue J0 α x))) + 2 ^ 2 = R (k + 1) := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact hspot α
  obtain ⟨-, κ', _, _, F, i', hF, hi', hinflF, hrelF, -⟩ :=
    Uniqueness.lift_bad _ (degLE_comp_glue H.hbad.1.1 J0 α) hrelα (t := 2) (by norm_num) hloc heq
  have hJ0R : J0 ⊆ rel D := Finset.union_subset (pair_subset_rel h1 j₀) (pair_subset_rel h2 j₀)
  have hiJ0 : P.idx j₀ ∉ J0 := fun h => idx_notMem_rel P j₀ (hJ0R h)
  have hderiv : deriv (P.idx j₀) (toReal (fun x => f (glue J0 α x))) =
      fun x => D (glue J0 α x) :=
    deriv_comp_glue hiJ0 (toReal f) α
  have hinflα : infl (fun x => f (glue J0 α x)) (P.idx j₀) = E α / 2 ^ Fintype.card κ := by
    rw [infl_eq_sum, hderiv]
  have hinfl0 : infl f (P.idx j₀) = (∑ z, D z ^ 2) / 2 ^ Fintype.card κ := infl_eq_sum f _
  have hinflF' : infl F i' ≤ infl cfg.f cfg.i := by
    rw [← H.hinfl j₀, hinfl0]
    have h5 : infl F i' * 4 = E α / 2 ^ Fintype.card κ := by
      rw [← hinflα, ← hinflF]
      norm_num
    have h6 : E α / 2 ^ Fintype.card κ ≤ 4 * ((∑ z, D z ^ 2) / 2 ^ Fintype.card κ) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hEα hpos.le
    linarith
  have hmin' := cfg.min_relDeriv F i' hF hi' hinflF'
  have hrelα' : (rel (deriv (P.idx j₀) (toReal (fun x => f (glue J0 α x))))).card + 4 ≤
      (rel D).card := by
    rw [hderiv]
    have h5 := Finset.card_le_card (rel_comp_glue D J0 α)
    rw [Finset.card_sdiff_of_subset hJ0R, h4] at h5
    have h6 := Finset.card_le_card hJ0R
    rw [h4] at h6
    omega
  have h7 : (rel D).card = (rel (deriv cfg.i (toReal cfg.f))).card := H.hrel j₀
  omega

lemma Hyp.card_CI_le (H : Hyp cfg P lab) : (CI P).card ≤ 2 := by
  by_cases h : (CI P).Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨b, hab⟩ := (mem_CI P).mp ha
    have hsub : CI P ⊆ {a, b} := by
      intro q hq
      obtain ⟨q', hq'⟩ := (mem_CI P).mp hq
      rw [← H.common_unique hq' hab]
      simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

lemma Hyp.hc (H : Hyp cfg P lab) : cfg.cval + 3 ≤ k + 1 := by
  have h1 := (BadConfig.params cfg H.setting).1
  have h2 := cfg.cval_add_sval
  omega

/-- The hitting set `CI ∪ (U ∩ X_j)` gives `g ≤ 2 + |(U ∩ X_j) \ CI|`. -/
theorem Hyp.gval_le_UX (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    badG (k + 1) ≤ 2 + ((P.U ∩ X P j) \ CI P).card := by
  obtain ⟨x₀, hx₀⟩ := supp_nonempty P j
  have hx₀' := mem_supp.mp hx₀
  have hx₀A := mem_A_of_ne P j hx₀'
  have hP0 := par_ne_zero_of_deriv P hx₀'
  have hmeet := H.hL.meets H.hbad.1.1 H.hc j (Y := X P j) subset_rfl
    (fun u hu t hl => mem_X_of_linked P hu hl) (P.idx j) hx₀A (α := P.par j x₀) (β := 0)
    (fun x hx hag => by
      have hPx : P.par j x = P.par j x₀ :=
        par_eq_of_agree P fun r hr => hag r (rel_par_subset_X P j hr)
      rw [toReal_eq_par_mul_chi P hx (by rw [hPx]; exact hP0), hPx]
      ring)
  have h1 := badG_le H.hbad hmeet
  have h2 := card_CI_union_le (P := P) (X P j)
  have h3 := H.card_CI_le
  omega

/-- **Refinement.** If `|(U ∩ X_j) \ CI| + 2 ≤ g`, then for every `u ∈ (U ∩ X_j) \ CI`,
`P_j(x) P_j(x^{(rep u)}) = 0`: otherwise fixing the coordinates of `X_j` outside the block of
`u` writes `f` as a combination of two characters, giving a smaller hitting set. -/
theorem Hyp.refine (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval))
    (hG : ((P.U ∩ X P j) \ CI P).card + 2 ≤ badG (k + 1))
    {u : κ} (hu : u ∈ (P.U ∩ X P j) \ CI P) (x : κ → ℤˣ) :
    P.par j x * P.par j (flip (rep (P.A j) u) x) = 0 := by
  by_contra hne
  set r := rep (P.A j) u with hr
  set Y := X P j \ blockOf (P.A j) u with hY
  set xz := lift (P.A j) x with hxz
  have hxzA : xz ∈ P.A j := lift_mem (P.flat j) x
  have hv0 : P.par j x ≠ 0 := left_ne_zero_of_mul hne
  have hv1 : P.par j (flip r x) ≠ 0 := right_ne_zero_of_mul hne
  have huX : u ∈ X P j := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
  have hrrel : r ∈ rel (P.par j) := (mem_X P).mp huX
  have hrr : rep (P.A j) r = r := rep_of_mem_rel_par P hrrel
  have hri : r ≠ P.idx j := by
    intro h
    rw [h] at hrrel
    exact idx_notMem_rel P j (mem_rel_of_mem_rel_param (P.idx_notMem_eqIdx j) hrrel)
  have hrW : r ∉ Wset P j := by
    simp [Wset, hri, hrr]
  have hagree : ∀ y ∈ P.A j, (∀ q ∈ Y, y q = xz q) →
      ∀ q ∈ rel (P.par j), q ≠ r → y q = x q := by
    intro y hy hag q hq hqr
    have hqY : q ∈ Y := by
      refine Finset.mem_sdiff.mpr ⟨rel_par_subset_X P j hq, fun hqB => hqr ?_⟩
      have h1 : rep (P.A j) q = rep (P.A j) u := rep_eq_rep_iff.mpr (mem_blockOf.mp hqB).symm
      rw [rep_of_mem_rel_par P hq] at h1
      exact h1
    rw [hag q hqY, hxz, lift_apply_of_mem_reps _ _ (rel_par_subset_reps P j hq)]
  have hs : sgn (x r) * sgn (x r) = 1 := sgn_mul_self _
  have hF : ∀ y ∈ P.A j, (∀ q ∈ Y, y q = xz q) →
      toReal f y = (P.par j x + P.par j (flip r x)) / 2 * chi (Wset P j) y +
        sgn (x r) * (P.par j x - P.par j (flip r x)) / 2 * chi (insert r (Wset P j)) y := by
    intro y hy hag
    have hPy : P.par j y = if y r = x r then P.par j x else P.par j (flip r x) := by
      split_ifs with hyr
      · exact par_eq_of_agree P fun q hq => by
          by_cases hqr : q = r
          · rw [hqr]
            exact hyr
          · exact hagree y hy hag q hq hqr
      · exact par_eq_of_agree P fun q hq => by
          by_cases hqr : q = r
          · rw [hqr]
            simp only [flip, Function.update_self]
            exact Int.units_ne_iff_eq_neg.mp hyr
          · rw [hagree y hy hag q hq hqr]
            simp [flip, Function.update_of_ne hqr]
    have hPy0 : P.par j y ≠ 0 := by
      rw [hPy]
      split_ifs <;> assumption
    rw [toReal_eq_par_mul_chi P hy hPy0]
    have hchi : chi (insert r (Wset P j)) y = sgn (y r) * chi (Wset P j) y := by
      unfold chi
      rw [Finset.prod_insert hrW]
    rw [hchi, hPy]
    split_ifs with hyr
    · rw [hyr]
      linear_combination
        (-(P.par j x - P.par j (flip r x)) / 2 * chi (Wset P j) y) * hs
    · have h1 : sgn (y r) = -sgn (x r) := by
        rw [Int.units_ne_iff_eq_neg.mp hyr, sgn_neg]
      rw [h1]
      linear_combination ((P.par j x - P.par j (flip r x)) / 2 * chi (Wset P j) y) * hs
  have hYX : Y ⊆ X P j := Finset.sdiff_subset
  have hYsat : ∀ q ∈ Y, ∀ t, Linked (P.A j) q t → t ∈ Y := by
    intro q hq t hl
    obtain ⟨hqX, hqB⟩ := Finset.mem_sdiff.mp hq
    refine Finset.mem_sdiff.mpr ⟨mem_X_of_linked P hqX hl, fun htB => hqB ?_⟩
    exact mem_blockOf.mpr ((mem_blockOf.mp htB).trans hl.symm)
  have hmeet := H.hL.meets H.hbad.1.1 H.hc j hYX hYsat r hxzA hF
  have h1 := badG_le H.hbad hmeet
  have h2 := card_CI_union_le (P := P) Y
  have h3 := H.card_CI_le
  have h4 : ((P.U ∩ Y) \ CI P).card + 1 ≤ ((P.U ∩ X P j) \ CI P).card := by
    have hsub : (P.U ∩ Y) \ CI P ⊆ ((P.U ∩ X P j) \ CI P).erase u := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqU, hqY⟩ := Finset.mem_inter.mp hq1
      obtain ⟨hqX, hqB⟩ := Finset.mem_sdiff.mp hqY
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hqU, hqX⟩, hq2⟩⟩
      rintro rfl
      exact hqB (mem_blockOf_self _ _)
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at h5
    have hpos : 0 < ((P.U ∩ X P j) \ CI P).card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  omega

lemma isTernary_par (j : Fin (2 ^ cfg.cval)) : IsTernary (P.par j) := by
  intro x
  have hu := uFlat_sq (P.flat j) (lift (P.A j) x)
  rw [ite_eq_left (lift_mem (P.flat j) x)] at hu
  show deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = 0 ∨
    deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = 1 ∨
    deriv (P.idx j) (toReal f) (lift (P.A j) x) * uFlat (P.A j) (lift (P.A j) x) = -1
  rcases eq_one_or_eq_neg_one_of_sq_eq_one hu with h | h <;>
    rcases deriv_toReal_cases f (P.idx j) (lift (P.A j) x) with h' | h' | h' <;>
    simp [h, h']

lemma Hyp.degLE_par (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    DegLE (P.par j) cfg.sval := by
  have hD : DegLE (deriv (P.idx j) (toReal f)) (eqCount (P.A j) + cfg.sval) := by
    rw [P.eqCount_eq j, cfg.cval_add_sval]
    have := H.hbad.1.1.deriv (P.idx j)
    simpa using this
  exact (degLE_iff_param (P.flat j) (fun y hy => deriv_eq_zero_of_notMem P j hy) _).mp hD

/-- `r = 2^s 𝔼 P_j²`. -/
lemma Hyp.rval_mul (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) :
    cfg.rval * 2 ^ Fintype.card κ = 2 ^ cfg.sval * ∑ x, P.par j x ^ 2 := by
  have h1 : infl f (P.idx j) =
      (∑ x, deriv (P.idx j) (toReal f) x ^ 2) / 2 ^ Fintype.card κ := infl_eq_sum f _
  have h2 : ∑ x, deriv (P.idx j) (toReal f) x ^ 2 =
      (1 / 2) ^ cfg.cval * ∑ x, P.par j x ^ 2 := by
    have := sum_sq_eq_of_flat' (P.flat j) (fun y hy => deriv_eq_zero_of_notMem P j hy)
    rw [P.eqCount_eq j] at this
    exact this
  have hk : (2 : ℝ) ^ k = 2 ^ cfg.cval * 2 ^ cfg.sval := by
    rw [← pow_add, cfg.cval_add_sval]
  have hc : (2 : ℝ) ^ cfg.cval * (1 / 2) ^ cfg.cval = 1 := by
    rw [← mul_pow]
    norm_num
  show 2 ^ k * infl cfg.f cfg.i * 2 ^ Fintype.card κ = _
  rw [← H.hinfl j, h1, mul_assoc, div_mul_cancel₀ _ two_pow_card_ne_zero, h2, hk]
  linear_combination (2 ^ cfg.sval * ∑ x, P.par j x ^ 2) * hc

/-- **The energy bound**: `R(P_j) + (r - 1)|J₀| ≤ 2 s r` for a set `J₀` of variables of `P_j`
along which `P_j` vanishes on one of every two neighbours. -/
theorem Hyp.energy (H : Hyp cfg P lab) (j : Fin (2 ^ cfg.cval)) {J₀ : Finset κ}
    (hJ₀ : J₀ ⊆ rel (P.par j)) (h0 : ∀ p ∈ J₀, ∀ x, P.par j x * P.par j (flip p x) = 0) :
    ((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card ≤ 2 * cfg.sval * cfg.rval := by
  have hJ : ∀ q ∈ rel (P.par j), ∃ T, q ∈ T ∧ fourier (P.par j) T ≠ 0 := fun q hq =>
    mem_rel_iff_occurs.mp hq
  have h := energy_bound (isTernary_par j) (H.degLE_par j) hJ₀ hJ h0
  have hE : (2 : ℝ) ^ cfg.sval * ∑ x, P.par j x ^ 2 = cfg.rval * 2 ^ Fintype.card κ :=
    (H.rval_mul j).symm
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have e1 : (J₀.card : ℝ) * 2 ^ cfg.sval * ∑ x, P.par j x ^ 2 =
      J₀.card * (cfg.rval * 2 ^ Fintype.card κ) := by
    rw [mul_assoc, hE]
  have e2 : (2 : ℝ) ^ (cfg.sval + 1) * cfg.sval * ∑ x, P.par j x ^ 2 =
      2 * cfg.sval * (cfg.rval * 2 ^ Fintype.card κ) := by
    rw [← hE]
    ring
  rw [e1, e2] at h
  have h' : (((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card) * 2 ^ Fintype.card κ ≤
      (2 * cfg.sval * cfg.rval) * 2 ^ Fintype.card κ := by
    have e3 : (((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * J₀.card) * 2 ^ Fintype.card κ =
        (((rel (P.par j)).card : ℝ) - J₀.card) * 2 ^ Fintype.card κ +
          J₀.card * (cfg.rval * 2 ^ Fintype.card κ) := by ring
    have e4 : (2 * cfg.sval * cfg.rval : ℝ) * 2 ^ Fintype.card κ =
        2 * cfg.sval * (cfg.rval * 2 ^ Fintype.card κ) := by ring
    rw [e3, e4]
    exact h
  exact le_of_mul_le_mul_right h' hpos

lemma injOn_rep_bad (HL : Labelled P lab) (j : Fin (2 ^ cfg.cval)) :
    Set.InjOn (rep (P.A j)) ((P.U ∩ X P j) \ CI P : Finset κ) := by
  intro u hu u' hu' h
  by_contra hne
  simp only [Finset.coe_sdiff, Finset.coe_inter, Set.mem_sdiff, Set.mem_inter_iff,
    Finset.mem_coe] at hu hu'
  exact hu.2 ((mem_CI P).mpr ⟨u', HL.common_of_U hu.1.1 hu'.1.1 hne (rep_eq_rep_iff.mp h)⟩)

end Main
/-- **Lemma 8**, with the bounds on `R(P_j)` it gives. -/
theorem lemma8 {k : ℕ} (cfg : BadConfig k) (hS : FirstFailure k) {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℤˣ) → ℤˣ} (P : Partition f cfg.cval (2 ^ cfg.cval)) {L : Type*} (lab : κ → L)
    (hb : Bad (k+1) f)
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card)
    (hlab1 : ∀ j α β, α ≠ β → Linked (supp (deriv (P.idx j) (toReal f))) α β → lab α = lab β)
    (hlab2 : ∀ j, ∀ α ∈ rel (deriv (P.idx j) (toReal f)), ∀ β ∈ rel (deriv (P.idx j) (toReal f)),
      lab α = lab β → Linked (supp (deriv (P.idx j) (toReal f))) α β)
    (hconst : ∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
      (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ))
    (j : Fin (2 ^ cfg.cval)) :
    badG (k + 1) ≤ 2 + P.G j ∧
      (P.G j + 2 ≤ badG (k + 1) →
        ((rel (P.par j)).card : ℝ) + (cfg.rval - 1) * ((badG (k + 1) : ℝ) - 2) ≤
          2 * cfg.sval * cfg.rval) ∧
      ((rel (P.par j)).card : ℝ) ≤ 2 * cfg.sval * cfg.rval := by
  have H : Hyp cfg P lab := ⟨hS, hb, hinfl, hrel, ⟨hlab1, hlab2, hconst⟩⟩
  have hg := H.gval_le_UX j
  have hUX := H.hL.card_UX_le j
  have hr := (BadConfig.params cfg hS).2.1
  refine ⟨by omega, fun hG => ?_, ?_⟩
  · set J₀ := ((P.U ∩ L8.X P j) \ L8.CI P).image (rep (P.A j)) with hJ₀def
    have hJ₀card : J₀.card = ((P.U ∩ L8.X P j) \ L8.CI P).card :=
      Finset.card_image_of_injOn (injOn_rep_bad H.hL j)
    have hJ₀ : J₀ ⊆ rel (P.par j) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      exact (L8.mem_X P).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
    have h0 : ∀ p ∈ J₀, ∀ x, P.par j x * P.par j (flip p x) = 0 := by
      intro p hp x
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact H.refine j (by omega) hu x
    have hE := H.energy j hJ₀ h0
    have hgJ : (badG (k + 1) : ℝ) - 2 ≤ J₀.card := by
      have h1 : badG (k + 1) ≤ 2 + J₀.card := by
        rw [hJ₀card]
        exact hg
      have h2 : (badG (k + 1) : ℝ) ≤ 2 + J₀.card := by exact_mod_cast h1
      linarith
    have hr1 : (0 : ℝ) ≤ cfg.rval - 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_left hgJ hr1
    linarith
  · have hE := H.energy j (J₀ := ∅) (Finset.empty_subset _) (by simp)
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hE
    exact hE

#print axioms Hyp.common_unique
#print axioms lemma8
end MaximalRelevantVariables.Uniqueness.Energy

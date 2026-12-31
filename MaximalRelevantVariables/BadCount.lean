module
public import MaximalRelevantVariables.BadComparison
/-! Column counts in the restricted class. -/
@[expose] public section
set_option linter.unusedSectionVars false
namespace MaximalRelevantVariables.Uniqueness.Comparison
open Finset
open MaximalRelevantVariables.Sec6 hiding IsOpt weight_bound count_C count_D count_one
section Count

variable {k : ℕ} {cfg : BadConfig k} {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ}

/-- **The weight after fixing `Z ∪ D ∪ {i_1, …, i_m}`.** Each remaining variable gives at least
`5/4` by Lemma 6 and (6), while on the `m` disjoint sets `{D_{i_j} f ≠ 0}` of total measure
`2^{-s} r` the restriction is constant. -/
theorem count_D (hS : FirstFailure k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hb : Bad (k+1) f)
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card) :
    5 * ((R (k + 1) : ℝ) + 2 -
        ((univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z).card -
        3 * 2 ^ cfg.cval) ≤ 8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) := by
  set D := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z with hD
  set J := P.Z ∪ D ∪ univ.image P.idx with hJ
  set Y := relSet f \ J with hY
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hopt : ∀ l, IsOpt cfg f (P.idx l) := fun l =>
    ⟨hb.1.1, hb.1.2, P.idx_rel l, (hinfl l).le, (hrel l).le,hb.2,hS⟩
  have hsuppne : ∀ l, (supp (deriv (P.idx l) (toReal f))).Nonempty := fun l => by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
    exact ⟨x, mem_supp.mpr hx⟩
  have heq : ∀ l, eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := fun l => by
    rw [← eqCount_hull (hsuppne l), ← P.eq_hull l, P.eqCount_eq l]
  have hnbrJ : ∀ l, insert (P.idx l) (nbr f (P.idx l)) ⊆ J := by
    intro l y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ l))
    · rw [← rel_deriv_eq_nbr] at hy
      by_cases hyZ : y ∈ P.Z
      · exact mem_union_left _ (mem_union_left _ hyZ)
      · exact mem_union_left _ (mem_union_right _
          (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l, mem_univ _, hy⟩, hyZ⟩))
  -- every remaining variable gives at least `5/4`
  have hlow : ∀ y ∈ Y, 5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f J a)) y := by
    intro y hy
    obtain ⟨hyrel, hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f y).mp (mem_relSet.mp hyrel)
    obtain ⟨l, hxl⟩ := P.cover x
    have hyext : y ∈ exterior f (P.idx l) := mem_sdiff.mpr ⟨hyrel, fun h => hyJ (hnbrJ l h)⟩
    have hyA : ∃ x ∈ hull (supp (deriv (P.idx l) (toReal f))), deriv y (toReal f) x ≠ 0 :=
      ⟨x, P.eq_hull l ▸ hxl, hx⟩
    have h1 := weight_bound hS (hopt l) (heq l) hyext hyA
    have h2 := sum_weight_sect_mono f ((subset_insert _ _).trans (hnbrJ l)) hyJ
    rw [← mul_sum] at h1 ⊢
    have h3 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 h3]
  -- every point gives at most `R_k / 2^k`, and nothing on the active points
  set U := univ.biUnion fun l => supp (deriv (P.idx l) (toReal f)) with hU
  have l₀ : Fin (2 ^ cfg.cval) := ⟨0, by positivity⟩
  obtain ⟨a₀, ha₀⟩ := hsuppne l₀
  have hup : ∀ a : κ → ℤˣ, ∑ y ∈ Y, weight (toReal (sect f J a)) y ≤
      (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k * (if a ∈ U then 1 else 0) := by
    intro a
    by_cases ha : a ∈ U
    · rw [ite_eq_left ha, mul_one, sub_self]
      obtain ⟨l, -, hal⟩ := mem_biUnion.mp ha
      have hc : toReal (sect f J a) = fun _ => toReal f a :=
        funext (toReal_sect_const (hnbrJ l) (mem_supp.mp hal))
      refine le_of_eq (sum_eq_zero fun y _ => ?_)
      rw [hc, weight_const]
    · rw [ite_eq_right ha, mul_zero, sub_zero]
      refine le_trans ?_
        (potential_le_R _ (degLE_sect_of_subset f hb.1.1 (hnbrJ l₀) (mem_supp.mp ha₀) a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hUcard : (U.card : ℝ) = cfg.rval / 2 ^ cfg.sval * 2 ^ Fintype.card κ := by
    have hdisj : ∀ l ∈ (univ : Finset (Fin (2 ^ cfg.cval))), ∀ l' ∈ univ, l ≠ l' →
        Disjoint (supp (deriv (P.idx l) (toReal f))) (supp (deriv (P.idx l') (toReal f))) := by
      intro l _ l' _ hll'
      refine (P.pairwiseDisjoint l l' hll').mono ?_ ?_
      · rw [P.eq_hull l]
        exact subset_hull _
      · rw [P.eq_hull l']
        exact subset_hull _
    have hl : ∀ l, ((supp (deriv (P.idx l) (toReal f))).card : ℝ) =
        infl cfg.f cfg.i * 2 ^ Fintype.card κ := by
      intro l
      rw [← hinfl l, infl]
      field_simp
    rw [hU, card_biUnion hdisj]
    push_cast
    rw [sum_congr rfl fun l _ => hl l, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      BadConfig.rval]
    have hks : (2 : ℝ) ^ k = 2 ^ cfg.cval * 2 ^ cfg.sval := by
      rw [← pow_add, cfg.cval_add_sval]
    rw [hks]
    push_cast
    field_simp
  have hsumY : (Y.card : ℝ) * (5 * 2 ^ Fintype.card κ) ≤
      4 * ∑ y ∈ Y, ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f J a)) y := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => hlow y hy
  have hsumA : ∑ y ∈ Y, ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f J a)) y ≤
      2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ Fintype.card κ - (R k : ℝ) / 2 ^ k * U.card) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, card_cube, nsmul_eq_mul, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hk2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : (Y.card : ℝ) * (5 * 2 ^ Fintype.card κ) ≤
      8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) * 2 ^ Fintype.card κ := by
    refine hsumY.trans ((mul_le_mul_of_nonneg_left hsumA (by norm_num)).trans (le_of_eq ?_))
    rw [hUcard, hk2]
    field_simp
    ring
  have h5 : (Y.card : ℝ) * 5 ≤ 8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) := by
    have : (Y.card : ℝ) * 5 * 2 ^ Fintype.card κ ≤
        8 * R k * (1 - cfg.rval / 2 ^ cfg.sval) * 2 ^ Fintype.card κ := by
      linarith [hmain]
    exact le_of_mul_le_mul_right this hpos
  -- the number of remaining variables
  have hYcard : (R (k + 1) : ℝ) + 2 - D.card - 3 * 2 ^ cfg.cval ≤ Y.card := by
    have hZ : P.Z.card ≤ 2 * (2 ^ cfg.cval - 1) := P.card_Z_le
    have hJc : J.card ≤ P.Z.card + D.card + 2 ^ cfg.cval := by
      have h1 := card_union_le P.Z D
      have h2 : (univ.image P.idx).card ≤ 2 ^ cfg.cval :=
        card_image_le.trans (by simp)
      have h3 : J.card ≤ (P.Z ∪ D).card + (univ.image P.idx).card :=
        card_union_le (P.Z ∪ D) (univ.image P.idx)
      omega
    have hYc : (relSet f).card ≤ Y.card + J.card := by
      calc (relSet f).card ≤ (relSet f \ J ∪ J).card := by
            refine card_le_card fun y hy => ?_
            by_cases hyJ : y ∈ J
            · exact mem_union_right _ hyJ
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyJ⟩)
        _ ≤ Y.card + J.card := card_union_le _ _
    rw [hb.1.2] at hYc
    have h1 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
    have h2 : R (k + 1) + 2 + 2 ≤ Y.card + D.card + 3 * 2 ^ cfg.cval + 2 := by omega
    have h3 : ((R (k + 1) + 2 + 2 : ℕ) : ℝ) ≤ (Y.card + D.card + 3 * 2 ^ cfg.cval + 2 : ℕ) := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  linarith

/-- **(6)**: a relevant variable of a function of degree at most `d` has weight at least
`2^{-d}`. -/
lemma weight_ge_of_mem_relSet {g : (κ → ℤˣ) → ℤˣ} {d : ℕ} (hg : DegLE (toReal g) d) {a : κ}
    (ha : a ∈ relSet g) : (1 / 2 : ℝ) ^ d ≤ weight (toReal g) a := by
  rw [weight_of_occurs ((occurs_toReal_iff g a).mpr ha)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hg a)

/-- **The weight after fixing `i_j` and `R(D_{i_j} f)`.** Every remaining variable gives at least
`1` by (6), and each one on which `f` depends in `A_j` gives at least `5/4` by Lemma 6. -/
theorem count_one (hS : FirstFailure k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hb : Bad (k+1) f)
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card) (l : Fin (2 ^ cfg.cval)) :
    (((exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
      4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
        (R (k + 1) - 1 - (rel (deriv cfg.i (toReal cfg.f))).card)) := by
  set H := insert (P.idx l) (nbr f (P.idx l)) with hH
  set E := (exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
    with hE
  set F := (exterior f (P.idx l)).filter fun y => ¬ ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
    with hF
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hopt : IsOpt cfg f (P.idx l) := ⟨hb.1.1, hb.1.2, P.idx_rel l, (hinfl l).le, (hrel l).le,hb.2,hS⟩
  have hsuppne : (supp (deriv (P.idx l) (toReal f))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
    exact ⟨x, mem_supp.mpr hx⟩
  have heq : eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := by
    rw [← eqCount_hull hsuppne, ← P.eq_hull l, P.eqCount_eq l]
  obtain ⟨a₀, ha₀⟩ := hsuppne
  have hext : ((exterior f (P.idx l)).card : ℝ) =
      R (k + 1) - 1 - (rel (deriv cfg.i (toReal cfg.f))).card := by
    have := card_exterior f (P.idx_rel l)
    rw [hb.1.2, ← rel_deriv_eq_nbr, hrel l] at this
    have h' : ((exterior f (P.idx l)).card : ℝ) + (rel (deriv cfg.i (toReal cfg.f))).card + 1 =
        R (k + 1) := by
      exact_mod_cast this
    linarith
  -- every remaining variable gives at least `1`
  have hlow1 : ∀ y ∈ exterior f (P.idx l), (2 : ℝ) ^ Fintype.card κ ≤
      ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f H a)) y := by
    intro y hy
    have hyH : y ∉ H := (mem_sdiff.mp hy).2
    have h1 := weight_le_avg_restrict (toReal f) H hyH
    have h2 := weight_ge_of_mem_relSet hb.1.1 (mem_sdiff.mp hy).1
    have h3 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ Fintype.card κ ≤
        ∑ a, weight (toReal (sect f H a)) y :=
      le_trans (mul_le_mul_of_nonneg_right h2 hpos.le) h1
    have h4 : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [← mul_sum]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    calc (2 : ℝ) ^ Fintype.card κ
        = 2 ^ (k + 1) * ((1 / 2) ^ (k + 1) * 2 ^ Fintype.card κ) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ _ := h5
  -- and those on which `f` depends in `A_j` give at least `5/4`
  have hlow2 : ∀ y ∈ E, 5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect f H a)) y := by
    intro y hy
    obtain ⟨hyext, x, hxA, hx⟩ := mem_filter.mp hy
    have h1 := weight_bound hS hopt heq hyext ⟨x, P.eq_hull l ▸ hxA, hx⟩
    have h2 := sum_weight_sect_mono f (subset_insert (P.idx l) (nbr f (P.idx l)))
      (mem_sdiff.mp hyext).2
    rw [← mul_sum] at h1 ⊢
    have h3 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 h3]
  -- every point gives at most `R_k / 2^k`, and nothing on `{D_{i_j} f ≠ 0}`
  have hup : ∀ a : κ → ℤˣ, ∑ y ∈ exterior f (P.idx l), weight (toReal (sect f H a)) y ≤
      (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k *
        (if deriv (P.idx l) (toReal f) a ≠ 0 then 1 else 0) := by
    intro a
    by_cases ha : deriv (P.idx l) (toReal f) a ≠ 0
    · rw [ite_eq_left ha, mul_one, sub_self]
      have hc : toReal (sect f H a) = fun _ => toReal f a :=
        funext (toReal_sect_const subset_rfl ha)
      refine le_of_eq (sum_eq_zero fun y _ => ?_)
      rw [hc, weight_const]
    · rw [ite_eq_right ha, mul_zero, sub_zero]
      refine le_trans ?_
        (potential_le_R _ (degLE_sect_of_subset f hb.1.1 subset_rfl (mem_supp.mp ha₀) a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hact : ∑ a : κ → ℤˣ, (if deriv (P.idx l) (toReal f) a ≠ 0 then (1 : ℝ) else 0) =
      cfg.rval / 2 ^ k * 2 ^ Fintype.card κ := by
    rw [← natCast_card_filter, BadConfig.rval]
    have : (univ.filter fun a => deriv (P.idx l) (toReal f) a ≠ 0) =
        supp (deriv (P.idx l) (toReal f)) := rfl
    rw [this, ← hinfl l, infl]
    field_simp
  have hsum : ∑ y ∈ exterior f (P.idx l), ∑ a : κ → ℤˣ,
      (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y ≤
      2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ Fintype.card κ -
        (R k : ℝ) / 2 ^ k * (cfg.rval / 2 ^ k * 2 ^ Fintype.card κ)) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, hact, sum_const, card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hlow : (((exterior f (P.idx l)).card : ℝ) + E.card / 4) * 2 ^ Fintype.card κ ≤
      ∑ y ∈ exterior f (P.idx l), ∑ a : κ → ℤˣ,
        (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y := by
    rw [← sum_filter_add_sum_filter_not (exterior f (P.idx l))
      (fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0)]
    have h1 := card_nsmul_le_sum E
      (fun y => ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y)
      (5 / 4 * 2 ^ Fintype.card κ) fun y hy => by
        have := hlow2 y hy
        linarith
    have h2 := card_nsmul_le_sum F
      (fun y => ∑ a : κ → ℤˣ, (2 : ℝ) ^ (k + 1) * weight (toReal (sect f H a)) y)
      (2 ^ Fintype.card κ) fun y hy => hlow1 y (mem_filter.mp hy).1
    rw [nsmul_eq_mul] at h1 h2
    have hc := card_filter_add_card_filter_not (s := exterior f (P.idx l))
      (fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0)
    have hc' : (E.card : ℝ) * 2 ^ Fintype.card κ + F.card * 2 ^ Fintype.card κ =
        (exterior f (P.idx l)).card * 2 ^ Fintype.card κ := by
      rw [← add_mul]
      congr 1
      exact_mod_cast hc
    linarith
  have hk2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : (((exterior f (P.idx l)).card : ℝ) + E.card / 4) * 2 ^ Fintype.card κ ≤
      (2 * R k * (1 - cfg.rval / 2 ^ k)) * 2 ^ Fintype.card κ := by
    refine hlow.trans (hsum.trans (le_of_eq ?_))
    rw [hk2]
    field_simp
  have h := le_of_mul_le_mul_right hmain hpos
  rw [hext] at h
  linarith

/-- **The columns.** Summing over the sets of the partition the number of variables on which
`f` depends there. -/
theorem count_C (hS : FirstFailure k) (P : Partition f cfg.cval (2 ^ cfg.cval))
    (hb : Bad (k+1) f)
    (hinfl : ∀ j, infl f (P.idx j) = infl cfg.f cfg.i)
    (hrel : ∀ j, (rel (deriv (P.idx j) (toReal f))).card =
      (rel (deriv cfg.i (toReal cfg.f))).card)
    (hcopy : ∀ j, (rel (deriv (P.idx j) (toReal f)) \
      eqIdx (supp (deriv (P.idx j) (toReal f)))).card ≤ cfg.hval) :
    ∑ y ∈ relSet f \ P.Z, (depCount P y : ℝ) ≤
      2 ^ cfg.cval * (cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
        (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) := by
  set C := relSet f \ P.Z with hC
  have hswap : ∑ y ∈ C, (depCount P y : ℝ) = ∑ l : Fin (2 ^ cfg.cval),
      ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) := by
    simp only [depCount, natCast_card_filter]
    exact sum_comm
  rw [hswap]
  have hbound : ∀ l : Fin (2 ^ cfg.cval),
      ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
        cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval)) := by
    intro l
    have hsuppne : (supp (deriv (P.idx l) (toReal f))).Nonempty := by
      obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f (P.idx l)).mp (mem_relSet.mp (P.idx_rel l))
      exact ⟨x, mem_supp.mpr hx⟩
    have heq : eqCount (supp (deriv (P.idx l) (toReal f))) = cfg.cval := by
      rw [← eqCount_hull hsuppne, ← P.eq_hull l, P.eqCount_eq l]
    have hEl : eqIdx (P.A l) = eqIdx (supp (deriv (P.idx l) (toReal f))) := by
      rw [P.eq_hull l, eqIdx_hull hsuppne]
    set K := rel (deriv (P.idx l) (toReal f)) \ eqIdx (supp (deriv (P.idx l) (toReal f)))
      with hK
    set E := (exterior f (P.idx l)).filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0
      with hE
    have hsub : (C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0) ⊆
        insert (P.idx l) K ∪ E := by
      intro y hy
      obtain ⟨hyC, hdep⟩ := mem_filter.mp hy
      obtain ⟨hyrel, hyZ⟩ := mem_sdiff.mp hyC
      by_cases hyH : y ∈ insert (P.idx l) (nbr f (P.idx l))
      · refine mem_union_left _ ?_
        rcases mem_insert.mp hyH with h | h
        · rw [h]
          exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_sdiff.mpr ⟨?_, fun hy' => hyZ ?_⟩)
          · rw [rel_deriv_eq_nbr]
            exact h
          · rw [← hEl] at hy'
            exact eqIdx_subset_Z P l hy'
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyrel, hyH⟩, hdep⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (insert (P.idx l) K) E
    have h3 := card_insert_le (P.idx l) K
    have h4 : K.card ≤ cfg.hval := hcopy l
    have h5 := count_one hS P hb hinfl hrel l
    have h6 : (rel (deriv cfg.i (toReal cfg.f))).card ≤ 2 * cfg.cval + cfg.hval := by
      have e1 : K.card + (eqIdx (supp (deriv (P.idx l) (toReal f)))).card =
          (rel (deriv (P.idx l) (toReal f))).card :=
        card_sdiff_add_card_eq_card (eqIdx_subset_rel hsuppne)
      have e2 := card_eqIdx_le (supp (deriv (P.idx l) (toReal f)))
      rw [heq] at e2
      have e3 := hrel l
      omega
    have h7 : ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ) ≤
        cfg.hval + 1 + E.card := by
      have : (C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card ≤
          cfg.hval + 1 + E.card := by
        omega
      exact_mod_cast this
    have h6' : ((rel (deriv cfg.i (toReal cfg.f))).card : ℝ) ≤ 2 * cfg.cval + cfg.hval := by
      exact_mod_cast h6
    linarith
  calc ∑ l : Fin (2 ^ cfg.cval),
        ((C.filter fun y => ∃ x ∈ P.A l, deriv y (toReal f) x ≠ 0).card : ℝ)
      ≤ ∑ _l : Fin (2 ^ cfg.cval), ((cfg.hval : ℝ) + 1 + 4 * (2 * R k *
          (1 - cfg.rval / 2 ^ k) - (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) :=
        sum_le_sum fun l _ => hbound l
    _ = 2 ^ cfg.cval * (cfg.hval + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - cfg.hval))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Count
#print axioms count_D
#print axioms count_C
end MaximalRelevantVariables.Uniqueness.Comparison

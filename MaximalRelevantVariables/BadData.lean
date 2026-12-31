module
public import MaximalRelevantVariables.BadCount
public import MaximalRelevantVariables.BadBinders
public import MaximalRelevantVariables.BadHit
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open MaximalRelevantVariables.Sec6 hiding exists_config_minEq count_C count_D card_rel_sdiff_eqIdx_le
open Comparison
theorem uniformAggregate {m g : ℕ} (hm : 1 ≤ m) (hg : 4 ≤ g)
    (r E : ℝ) (hr : 3 / 2 ≤ r) (X : Fin m → ℝ) (R C : Fin m → ℕ)
    (charge : ∀ j, X j ≤ R j - (1 - 1 / (m : ℝ)) * C j)
    (sub : ∀ j, C j ≤ R j) (hit : ∀ j, g ≤ 2 + C j)
    (base : ∀ j, (R j : ℝ) ≤ E)
    (special : ∀ j, C j + 2 ≤ g →
      (R j : ℝ) + (r - 1) * ((g : ℝ) - 2) ≤ E) :
    (g : ℝ) - 1 ≤ ⌊E⌋₊ ∧
    ∑ j, X j ≤ m * (⌊E⌋₊ : ℝ) - (m - 1) * ((g : ℝ) - 1) := by
  have cap (j) : (R j : ℝ) ≤ ⌊E⌋₊ := by exact_mod_cast Nat.le_floor (base j)
  have cases' (j) : (g : ℝ) - 1 ≤ C j ∨
      ((g : ℝ) - 2 ≤ C j ∧ (R j : ℝ) + 1 ≤ ⌊E⌋₊) := by
    by_cases h : C j + 2 ≤ g
    · have h4 : (4 : ℝ) ≤ g := by exact_mod_cast hg
      have save : (1 : ℝ) ≤ (r - 1) * ((g : ℝ) - 2) := by nlinarith
      have he : ((R j + 1 : ℕ) : ℝ) ≤ E := by
        push_cast
        linarith [special j h]
      have ht : (g : ℝ) ≤ 2 + C j := by exact_mod_cast hit j
      exact Or.inr ⟨by linarith, by exact_mod_cast Nat.le_floor he⟩
    · have ht : (g : ℝ) ≤ (C j : ℝ) + 1 := by
        exact_mod_cast (show g ≤ C j + 1 by omega)
      exact Or.inl (by linarith)
  refine ⟨?_, sum_le_of_forall' hm X (fun j => (R j : ℝ)) (fun j => (C j : ℝ))
    _ _ charge cap cases'⟩
  let j : Fin m := ⟨0, hm⟩
  have hj : (C j : ℝ) ≤ R j := by exact_mod_cast sub j
  rcases cases' j with h | ⟨h,h'⟩ <;> linarith [cap j]

theorem section_data {k : ℕ} (hS : FirstFailure k) (cfg₀ : BadConfig k) :
    (∃ (s c h g : ℕ) (r : ℝ) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
        (C D : Finset α) (dd t : α → ℕ) (inf : α → ℝ),
        c + s = k ∧ 2 ≤ s ∧ 1 ≤ c ∧
        3 / 2 ≤ r ∧ r ≤ 2 ^ s ∧ (h : ℝ) ≤ 2 * s * r ∧
        (R (k + 1) : ℝ) * r ≤ (k + 1) * 2 ^ k ∧
        (((k : ℝ) + 3) ^ 2 < 2 ^ g) ∧ (∃ z : ℤ, (2:ℝ)^s*r = 2*z) ∧ (g : ℝ) - 1 ≤ h ∧ h = ⌊2 * (s : ℝ) * r⌋₊ ∧
        D ⊆ C ∧ (R (k + 1) : ℝ) - 2 * (2 ^ c - 1) ≤ C.card ∧
        (∑ y ∈ C, inf y / dd y ≤ 1) ∧ (∀ y ∈ C, r ≤ 2 ^ k * inf y) ∧
        (∀ y ∈ C, 1 ≤ dd y) ∧ (∀ y ∈ C, (2 : ℝ) ^ dd y * 2 ^ c ≤ 2 ^ (k + 1) * t y) ∧
        (∑ y ∈ D, (t y : ℝ) ≤ 2 ^ c * h) ∧
        (∑ y ∈ C, (t y : ℝ) ≤
          2 ^ c * (h + 1 + 4 * (2 * R k * (1 - r / 2 ^ k) - (R (k + 1) - 1 - 2 * c - h)))) ∧
        5 * ((R (k + 1) : ℝ) + 2 - D.card - 3 * 2 ^ c) ≤ 8 * R k * (1 - r / 2 ^ s) ∧
        (D.card : ℝ) ≤ 2 ^ c * h - (2 ^ c - 1) * (g - 1)) := by
    obtain ⟨cfg,hmin⟩ := exists_config_minEq cfg₀ hS
    have hp := cfg.params hS
    have hc1 := cfg.cval_pos hS
    have hb0 : Bad (k+1) cfg.f := ⟨⟨cfg.deg,cfg.card_rel⟩,cfg.noncanonical⟩
    obtain ⟨κ, _, _, f, P, lab, hb, hinfl, hrel, hlab1, hlab2, hconst⟩ :=
      Binders.bad_partition7 hb0 (inverse_of_induction hS.ih) cfg.irel
    have hfdeg := hb.1.1
    have hfcard := hb.1.2
    change Partition f cfg.cval (2 ^ cfg.cval) at P
    have h8 := fun j => Energy.lemma8 cfg hS P lab hb hinfl hrel hlab1 hlab2 hconst j
    set C := relSet f \ P.Z with hC
    set D := (univ.biUnion fun j => rel (deriv (P.idx j) (toReal f))) \ P.Z with hD
    have hCZ : ∀ y ∈ C, y ∉ P.Z := fun y hy => (mem_sdiff.mp hy).2
    have hDC : D ⊆ C := by
      intro y hy
      obtain ⟨hy1, hyZ⟩ := mem_sdiff.mp hy
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp hy1
      refine mem_sdiff.mpr ⟨?_, hyZ⟩
      rw [← rel_toReal]
      exact rel_deriv_subset _ _ hj
    have hCcard : (R (k + 1) : ℝ) - 2 * (2 ^ cfg.cval - 1) ≤ C.card := by
      have h1 : P.Z.card ≤ 2 * (2 ^ cfg.cval - 1) := P.card_Z_le
      have h2 : (relSet f).card ≤ C.card + P.Z.card := by
        calc (relSet f).card ≤ (relSet f \ P.Z ∪ P.Z).card := by
              refine card_le_card fun y hy => ?_
              by_cases hyZ : y ∈ P.Z
              · exact mem_union_right _ hyZ
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyZ⟩)
          _ ≤ C.card + P.Z.card := card_union_le _ _
      rw [hfcard] at h2
      have h3 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
      have h1' : (P.Z.card : ℝ) ≤ 2 * ((2 : ℝ) ^ cfg.cval - 1) := by
        have : (P.Z.card : ℝ) ≤ ((2 * (2 ^ cfg.cval - 1) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_sub h3] at this
        push_cast at this
        exact this
      have h2' : (R (k + 1) : ℝ) ≤ C.card + P.Z.card := by exact_mod_cast h2
      linarith
    have hcopy : ∀ j, (rel (deriv (P.idx j) (toReal f)) \
        eqIdx (supp (deriv (P.idx j) (toReal f)))).card ≤ cfg.hval := by
      intro j
      have hsuppne : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
        obtain ⟨x, hx⟩ :=
          (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
        exact ⟨x, mem_supp.mpr hx⟩
      have heq : eqCount (supp (deriv (P.idx j) (toReal f))) = cfg.cval := by
        rw [← eqCount_hull hsuppne, ← P.eq_hull j, P.eqCount_eq j]
      exact card_rel_sdiff_eqIdx_le hmin
        ⟨hfdeg, hfcard, P.idx_rel j, (hinfl j).le, (hrel j).le,hb.2,hS⟩ heq
    have hCt := count_C hS P hb hinfl hrel hcopy
    have h5 := count_D hS P hb hinfl hrel
    -- the value `h = ⌊2 s r⌋` bounds `h` of the optimal configuration and every `R(P_j)`
    set h₀ := ⌊2 * (cfg.sval : ℝ) * cfg.rval⌋₊ with hh₀
    have hr0 : (0 : ℝ) ≤ cfg.rval := by linarith [hp.2.1]
    have hh₀le : (h₀ : ℝ) ≤ 2 * cfg.sval * cfg.rval := Nat.floor_le (by positivity)
    have hvh : (cfg.hval : ℝ) ≤ h₀ := by
      have h : cfg.hval ≤ h₀ := Nat.le_floor hp.2.2.2.1
      exact_mod_cast h
    have hm1 : 1 ≤ 2 ^ cfg.cval := Nat.one_le_two_pow
    have hmR : ((2 ^ cfg.cval : ℕ) : ℝ) = (2 : ℝ) ^ cfg.cval := by push_cast; ring
    have hsub : ∀ j, rel (deriv (P.idx j) (toReal f)) \ P.Z ⊆ rel (P.par j) := by
      intro j y hy
      obtain ⟨hyr, hyZ⟩ := mem_sdiff.mp hy
      refine rel_sdiff_eqIdx_subset_rel_param (P.flat j) (fun x hx => ?_) (mem_sdiff.mpr ⟨hyr, ?_⟩)
      · by_contra hne
        exact hx (by rw [P.eq_hull j]; exact subset_hull _ (mem_supp.mpr hne))
      · exact fun h => hyZ (mem_biUnion.mpr ⟨j, mem_univ _, h⟩)
    have hsum := card_eq_sum_inv P
    rw [← hD] at hsum
    have hper := fun j => sum_inv_le P hm1 j (hsub j)
    have hDt : ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * h₀ := by
      have hle : ∀ y ∈ D, depCount P y ≤ (idxSet P y).card := by
        intro y hy
        refine card_le_card fun l hl => ?_
        obtain ⟨x, hxA, hx⟩ := (mem_filter.mp hl).2
        obtain ⟨j', -, hj'⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
        obtain ⟨j'', hyj'', hxj''⟩ := P.exists_of_deriv_ne_zero hconst hx ⟨j', hj'⟩
        have hl' : l = j'' := by
          by_contra hne
          exact Finset.disjoint_left.mp (P.pairwiseDisjoint l j'' hne) hxA hxj''
        exact mem_filter.mpr ⟨mem_univ _, hl' ▸ hyj''⟩
      have h1 : ∑ y ∈ D, depCount P y ≤ ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card := by
        rw [← sum_card_idxSet]
        exact sum_le_sum hle
      have h2 : ∀ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card ≤ cfg.hval := by
        intro j
        refine le_trans (card_le_card fun y hy => ?_) (hcopy j)
        obtain ⟨hyr, hyZ⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hyr, fun h => hyZ (mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩)⟩
        have hne : (supp (deriv (P.idx j) (toReal f))).Nonempty := by
          obtain ⟨x, hx⟩ :=
            (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
          exact ⟨x, mem_supp.mpr hx⟩
        rw [P.eq_hull j, eqIdx_hull hne]
        exact h
      have h3 : ∑ y ∈ D, depCount P y ≤ 2 ^ cfg.cval * cfg.hval := by
        refine h1.trans ?_
        calc ∑ j, (rel (deriv (P.idx j) (toReal f)) \ P.Z).card ≤ ∑ _j : Fin (2 ^ cfg.cval),
              cfg.hval := sum_le_sum fun j _ => h2 j
          _ = 2 ^ cfg.cval * cfg.hval := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have h3' : ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * cfg.hval := by exact_mod_cast h3
      calc ∑ y ∈ D, (depCount P y : ℝ) ≤ 2 ^ cfg.cval * cfg.hval := h3'
        _ ≤ 2 ^ cfg.cval * h₀ := mul_le_mul_of_nonneg_left hvh (by positivity)
    have hg4 : 4 ≤ badG (k+1) := by
      have h9 := Hit.lemma9 hS cfg
      by_contra! h
      have hu : (2:ℝ)^badG (k+1) ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hkk : (4:ℝ) ≤ k := by exact_mod_cast cfg.lowerK hS
      nlinarith
    obtain ⟨hg1,hm⟩ := uniformAggregate hm1 hg4 cfg.rval (2 * cfg.sval * cfg.rval)
      hp.2.1 _ (fun j => (rel (P.par j)).card) P.G hper
      (fun j => card_le_card (sdiff_subset : rel (P.par j) \ _ ⊆ _))
      (fun j => (h8 j).1) (fun j => (h8 j).2.2) (fun j => (h8 j).2.1)
    rw [← hsum, hmR] at hm
    have hCt' : ∑ y ∈ C, (depCount P y : ℝ) ≤
        2 ^ cfg.cval * (h₀ + 1 + 4 * (2 * R k * (1 - cfg.rval / 2 ^ k) -
          (R (k + 1) - 1 - 2 * cfg.cval - h₀))) := by
      refine hCt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith
    refine ⟨cfg.sval, cfg.cval, h₀, badG (k + 1), cfg.rval, κ, inferInstance, inferInstance,
      C, D, colDeg f P.Z, depCount P, fun y => infl f y,
      cfg.cval_add_sval, hp.1, hc1, hp.2.1, hp.2.2.1, hh₀le, hp.2.2.2.2, Hit.lemma9 hS cfg, cfg.even_grid hS, hg1, hh₀,
      hDC, hCcard, sum_infl_div_colDeg_le P.Z C hCZ, ?_, ?_, ?_, hDt, hCt', h5, hm⟩
    · intro y hy
      exact mul_le_mul_of_nonneg_left (cfg.min_infl f y hb (mem_sdiff.mp hy).1)
        (by positivity)
    · intro y hy
      exact one_le_colDeg (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
    · intro y hy
      have := colDeg_bound P hfdeg (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
      exact_mod_cast this
#print axioms section_data
end MaximalRelevantVariables.Uniqueness

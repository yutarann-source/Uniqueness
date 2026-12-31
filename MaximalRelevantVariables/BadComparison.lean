module
public import MaximalRelevantVariables.BadParameters
public import MaximalRelevantVariables.ZeroCommon
public import MaximalRelevantVariables.Section6
/-! Lemma 6, adapted from Section6.lean. Both doubled functions belong to
the restricted class by the inverse theorem. -/
@[expose] public section
set_option linter.unusedSectionVars false
namespace MaximalRelevantVariables.Uniqueness.Comparison
open Finset
open MaximalRelevantVariables.Sec6 hiding IsOpt isOpt_self notMem_onlyOn_of_not_linked dbl_setup fourier_ind_eq_zero_c0 exists_mem_supp_c0 notMem_onlyOn_of_mem_eqIdx dbl_flat fourier_ind_eq_zero fourier_indS_empty_pos fourier_indS_of_not_constOn symmDiff_empty' exists_mem_supp weight_bound_of_key notMem_rel_deriv_of_exterior weight_bound_c0 weight_bound count_c0 hval_eq_of_cval_eq_zero MinEq exists_config_minEq card_rel_sdiff_eqIdx_le
section Opt

variable {k : ℕ}

/-- `(g, j)` is optimal for the order of (9): a maximizer with a relevant index `j` of least
influence and least `R(D_j g)`. -/
def IsOpt (cfg : BadConfig k) {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ)
    (j : κ) : Prop :=
  DegLE (toReal g) (k + 1) ∧ (relSet g).card = R (k + 1) ∧ j ∈ relSet g ∧
    infl g j ≤ infl cfg.f cfg.i ∧
    (rel (deriv j (toReal g))).card ≤ (rel (deriv cfg.i (toReal cfg.f))).card ∧
    (¬ CanonicalOn g (k+1)) ∧ FirstFailure k

variable {cfg : BadConfig k} {κ : Type} [Fintype κ] [DecidableEq κ] {g : (κ → ℤˣ) → ℤˣ} {j : κ}

lemma IsOpt.infl_eq (h : IsOpt cfg g j) : infl g j = infl cfg.f cfg.i :=
  le_antisymm h.2.2.2.1 (cfg.min_infl g j ⟨⟨h.1,h.2.1⟩,h.2.2.2.2.2.1⟩ h.2.2.1)

lemma IsOpt.card_rel_eq (h : IsOpt cfg g j) :
    (rel (deriv j (toReal g))).card = (rel (deriv cfg.i (toReal cfg.f))).card :=
  le_antisymm h.2.2.2.2.1 (cfg.min_relDeriv g j ⟨⟨h.1,h.2.1⟩,h.2.2.2.2.2.1⟩ h.2.2.1 h.2.2.2.1)

lemma IsOpt.eqCount_le (h : IsOpt cfg g j) :
    eqCount (supp (deriv j (toReal g))) ≤ cfg.cval :=
  cfg.max_c g j ⟨⟨h.1,h.2.1⟩,h.2.2.2.2.2.1⟩ h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

lemma isOpt_self (cfg : BadConfig k) (hS : FirstFailure k) : IsOpt cfg cfg.f cfg.i :=
  ⟨cfg.deg, cfg.card_rel, cfg.irel, le_rfl, le_rfl,cfg.noncanonical,hS⟩

lemma notMem_onlyOn_of_not_linked {a b : κ} (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ) : j ∉ onlyOn g a b ε := by
  obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl (-ε)
  have := Sec6.mem_relSet_onSide_of_deriv g hab hja hjb (mem_supp.mp hx) hxε
  simp only [onlyOn, mem_sdiff]
  exact fun h => h.1.2 this

/-- **The doubling step.** If `a, b` are not linked on `{D_j g ≠ 0}` and some variable is relevant
on one side only, both doublings are optimal, and `𝔼 I χ_{ab} = 0`. -/
theorem dbl_setup (hg : IsOpt cfg g j) {a b : κ} (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b)
    (hne : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty) :
    fourier (ind (deriv j (toReal g))) {a, b} = 0 ∧
      ∀ ε : ℤˣ, IsOpt cfg (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) := by
  have hmax : IsMax (k + 1) g := ⟨hg.1, hg.2.1⟩
  have hcardV := card_onlyOn_eq g hmax hab
  have hne' : ∀ ε : ℤˣ, (onlyOn g a b ε).Nonempty := by
    have h1 : (onlyOn g a b 1).Nonempty := by
      rcases hne with h | h
      · exact h
      · rw [← card_pos, hcardV, card_pos]; exact h
    have h2 : (onlyOn g a b (-1)).Nonempty := by
      rw [← card_pos, ← hcardV, card_pos]; exact h1
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h1
    · exact h2
  have hjV := notMem_onlyOn_of_not_linked hab hja hjb hnl
  have hjside : ∀ ε : ℤˣ, j ∈ relSet (onSide a b ε g) := fun ε => by
    obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl ε
    exact Sec6.mem_relSet_onSide_of_deriv g hab hja hjb (mem_supp.mp hx) hxε
  have hGmax : ∀ ε : ℤˣ, IsMax (k + 1) (dbl a b ε (onlyOn g a b ε) g) := fun ε =>
    isMax_dbl g hmax hab ε (hne' ε)
  have hBad (ε : ℤˣ) : Bad (k+1) (dbl a b ε (onlyOn g a b ε) g) :=
    ⟨hGmax ε,fun h => hg.2.2.2.2.2.1
      (inverse_of_induction hg.2.2.2.2.2.2.ih g hmax hab ε (hne' ε) h)⟩
  have hGj : ∀ ε : ℤˣ, Sum.inl j ∈ relSet (dbl a b ε (onlyOn g a b ε) g) := fun ε =>
    (inl_mem_relSet_dbl_of_ne g hab ε (notMem_onlyOn_left g a b ε) (notMem_onlyOn_right g a b ε)
      hja hjb).mpr (hjside ε)
  set c : ℤˣ → ℕ := fun ε => ((supp (deriv j (toReal g))).filter fun x => x a * x b = ε).card
    with hc
  have hinfl : ∀ ε : ℤˣ, infl (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) =
      2 * (c ε : ℝ) / 2 ^ Fintype.card κ := fun ε =>
    infl_dbl g hab ε (notMem_onlyOn_left g a b ε) (notMem_onlyOn_right g a b ε) hja hjb (hjV ε)
  have hsum : c 1 + c (-1) = (supp (deriv j (toReal g))).card := card_side_add _ a b
  have hge : ∀ ε : ℤˣ, ((supp (deriv j (toReal g))).card : ℝ) ≤ 2 * c ε := by
    intro ε
    have h1 := cfg.min_infl _ _ (hBad ε) (hGj ε)
    rw [hinfl, ← hg.infl_eq, infl] at h1
    exact (div_le_div_iff_of_pos_right two_pow_card_pos).mp h1
  have h1 := hge 1
  have h2 := hge (-1)
  have hsum' : (c 1 : ℝ) + c (-1) = (supp (deriv j (toReal g))).card := by exact_mod_cast hsum
  have heq : (c 1 : ℝ) = c (-1) := by linarith
  refine ⟨?_, fun ε => ?_⟩
  · rw [fourier_ind_pair _ hab]
    simp only [hc] at heq
    rw [heq, sub_self, mul_zero]
  have hinfl_eq : infl (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j) = infl g j := by
    rw [hinfl, infl]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> linarith
  have hderiv : ∀ ε' : ℤˣ, deriv (Sum.inl j) (toReal (dbl a b ε' (onlyOn g a b ε') g)) =
      dbl a b ε' (onlyOn g a b ε') (deriv j (toReal g)) := fun ε' => by
    rw [toReal_dbl, deriv_dbl_inl _ ε' _ hja hjb (hjV ε')]
  have hadd := card_rel_dbl_add_le g (deriv j (toReal g)) hab
    (fun ε' => rel_onSide_deriv_subset g hja hjb ε')
  have hlow : ∀ ε' : ℤˣ, (rel (deriv cfg.i (toReal cfg.f))).card ≤
      (rel (dbl a b ε' (onlyOn g a b ε') (deriv j (toReal g)))).card := by
    intro ε'
    have h := cfg.min_relDeriv _ _ (hBad ε') (hGj ε')
      (by
        have : infl (dbl a b ε' (onlyOn g a b ε') g) (Sum.inl j) = infl g j := by
          rw [hinfl, infl]
          congr 1
          rcases Int.units_eq_one_or ε' with rfl | rfl <;> linarith
        rw [this]
        exact hg.2.2.2.1)
    rwa [hderiv] at h
  refine ⟨(hGmax ε).1, (hGmax ε).2, hGj ε, hinfl_eq.trans_le hg.2.2.2.1, ?_, (hBad ε).2,hg.2.2.2.2.2.2⟩
  rw [hderiv]
  have e1 := hlow 1
  have e2 := hlow (-1)
  have e3 := hg.card_rel_eq
  rcases Int.units_eq_one_or ε with rfl | rfl <;> omega

/-- **Lemma 6, first assertion, for `c = 0`.** If `D_y g` vanishes off a flat `B` not using `j, y`,
then every nonempty mask whose character is constant on `B` has `𝔼 I χ_S = 0`, where `I` is the
indicator of `{D_j g ≠ 0}`. -/
theorem fourier_ind_eq_zero_c0 (hc : cfg.cval = 0) (n : ℕ) :
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j y : κ)
      (B : Finset (κ → ℤˣ)) (S : Finset κ), S.card = n → IsOpt cfg g j → y ∈ relSet g →
      y ∉ rel (deriv j (toReal g)) → IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → S.Nonempty → ConstOn S B →
      fourier (ind (deriv j (toReal g))) S = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ _ _ g j y B S hSn hg hy hyj hB hjB hyB hvan hSne hconst
  obtain ⟨a, haS, b, hbS, hab, hlink⟩ := exists_linked_of_constOn hB hconst hSne
  have haE : a ∈ eqIdx B := mem_eqIdx.mpr ⟨b, Ne.symm hab, hlink⟩
  have hbE : b ∈ eqIdx B := mem_eqIdx.mpr ⟨a, hab, hlink.symm⟩
  have hja : j ≠ a := fun h => hjB (h ▸ haE)
  have hjb : j ≠ b := fun h => hjB (h ▸ hbE)
  have hya : y ≠ a := fun h => hyB (h ▸ haE)
  have hyb : y ≠ b := fun h => hyB (h ▸ hbE)
  obtain ⟨x₀, hx₀⟩ := hB.1
  set ε := x₀ a * x₀ b with hε
  have hBε : ∀ x ∈ B, x a * x b = ε := fun x hx => hlink x hx x₀ hx₀
  have hyV : y ∈ onlyOn g a b ε := mem_onlyOn_of_vanish g hab hya hyb hy hvan hBε
  have hc0 : eqCount (supp (deriv j (toReal g))) = 0 := Nat.le_zero.mp (hc ▸ hg.eqCount_le)
  have hnl := not_linked_of_eqCount_eq_zero hc0 hab
  have hneV : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty := by
    rcases Int.units_eq_one_or ε with h | h
    · exact Or.inl ⟨y, h ▸ hyV⟩
    · exact Or.inr ⟨y, h ▸ hyV⟩
  obtain ⟨hpair, hGopt⟩ := dbl_setup hg hab hja hjb hnl hneV
  set T := S \ {a, b} with hT
  have hTa : a ∉ T := by simp [hT]
  have hTb : b ∉ T := by simp [hT]
  have hS_eq : S = insert a (insert b T) := by
    ext c
    simp only [hT, mem_insert, mem_sdiff, mem_singleton, not_or]
    constructor
    · intro hc
      by_cases hca : c = a
      · exact Or.inl hca
      · by_cases hcb : c = b
        · exact Or.inr (Or.inl hcb)
        · exact Or.inr (Or.inr ⟨hc, hca, hcb⟩)
    · rintro (rfl | rfl | ⟨hc, -⟩)
      · exact haS
      · exact hbS
      · exact hc
  by_cases hTe : T = ∅
  · have : S = {a, b} := by rw [hS_eq, hTe]; simp
    rw [this]
    exact hpair
  have hTne : T.Nonempty := nonempty_iff_ne_empty.mpr hTe
  have hTcard : T.card < n := by
    have h1 : S.card = T.card + 2 := by
      rw [hS_eq, card_insert_of_notMem (by simp [hab, hTa]), card_insert_of_notMem hTb]
    omega
  have hTconst : ConstOn T B := by
    have hsd : symmDiff S {a, b} = T := by
      ext c
      simp only [mem_symmDiff, hT, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · rcases h1 with rfl | rfl
          · exact absurd haS h2
          · exact absurd hbS h2
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, h2⟩
    rw [← hsd]
    exact hconst.symmDiff ((constOn_pair_iff hab).mpr hlink)
  have h1 : fourier (ind (deriv j (toReal g))) T = 0 :=
    ih T.card hTcard g j y B T rfl hg hy hyj hB hjB hyB hvan hTne hTconst
  set V := onlyOn g a b ε with hV
  have haV : a ∉ V := notMem_onlyOn_left g a b ε
  have hbV : b ∉ V := notMem_onlyOn_right g a b ε
  have hjV : j ∉ V := notMem_onlyOn_of_not_linked hab hja hjb hnl ε
  have hG := hGopt ε
  have hyG : (Sum.inl y : κ ⊕ V) ∈ relSet (dbl a b ε V g) :=
    (inl_mem_relSet_dbl_of_ne g hab ε haV hbV hya hyb).mpr (onlyOn_subset g a b ε hyV)
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε V g)) = dbl a b ε V (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hyjG : (Sum.inl y : κ ⊕ V) ∉ rel (deriv (Sum.inl j) (toReal (dbl a b ε V g))) := by
    rw [hderiv]
    intro h
    exact hyj (mem_rel_of_mem_rel_onSide _ ε hya hyb
      (mem_rel_onSide_of_inl _ hab ε haV hbV hya hyb h))
  have h2 := ih T.card hTcard (dbl a b ε V g) (Sum.inl j) (Sum.inl y) (liftB V B)
    (T.map Function.Embedding.inl) (card_map _) hG hyG hyjG (isFlat_liftB V hB)
    (inl_notMem_eqIdx_liftB hB.1 hjB) (inl_notMem_eqIdx_liftB hB.1 hyB)
    (deriv_dbl_vanish g ε haV hbV hyV hvan) (hTne.map) (constOn_liftB hTconst)
  rw [hderiv, ind_dbl] at h2
  rw [hS_eq]
  by_cases hTV : Disjoint T V
  · rw [fourier_dbl_of_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sgn_ne_zero ε)
  · rw [fourier_dbl_of_not_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    have h3 : sgn ε * fourier (ind (deriv j (toReal g))) (insert a (insert b T)) = 0 := by
      linarith
    exact (mul_eq_zero.mp h3).resolve_left (sgn_ne_zero ε)

/-- **Lemma 6, first assertion, consequence for `c = 0`.** If `D_y g` vanishes off a flat `B`
not using `j, y`, then `B` meets `{D_j g ≠ 0}`. -/
theorem exists_mem_supp_c0 (hc : cfg.cval = 0) (hg : IsOpt cfg g j) {y : κ} (hy : y ∈ relSet g)
    (hyj : y ∉ rel (deriv j (toReal g))) {B : Finset (κ → ℤˣ)} (hB : IsFlat B)
    (hjB : j ∉ eqIdx B) (hyB : y ∉ eqIdx B) (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0) :
    ∃ x ∈ B, deriv j (toReal g) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set φ := ind (deriv j (toReal g)) with hφ
  set ψ : (κ → ℤˣ) → ℝ := fun x => if x ∈ B then 1 else 0 with hψ
  have hlhs : ∑ x, φ x * ψ x = 0 := sum_eq_zero fun x _ => by
    by_cases hx : x ∈ B
    · simp [hφ, ind, hcon x hx]
    · simp [hψ, hx]
  have hrhs : ∑ S, fourier φ S * fourier ψ S = fourier φ ∅ * fourier ψ ∅ := by
    refine sum_eq_single ∅ (fun S _ hS => ?_) (fun h => absurd (mem_univ _) h)
    by_cases hcS : ConstOn S B
    · rw [hφ, fourier_ind_eq_zero_c0 hc S.card g j y B S rfl hg hy hyj hB hjB hyB hvan
        (nonempty_iff_ne_empty.mpr hS) hcS, zero_mul]
    · have hsum : ∑ x, ψ x * chi S x = ∑ x ∈ B, chi S x := by
        simp only [hψ, ite_mul, one_mul, zero_mul]
        rw [sum_ite_mem, univ_inter]
      have hψS : fourier ψ S = 0 := by
        rw [fourier, hsum, sum_chi_eq_zero_of_not_constOn hB hcS, mul_zero]
      rw [hψS, mul_zero]
  have h := sum_mul_eq φ ψ
  rw [hlhs, hrhs] at h
  obtain ⟨x₁, hx₁⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
  obtain ⟨x₀, hx₀⟩ := hB.1
  have hφ0 : 0 < fourier φ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ φ x * chi ∅ x := fun x _ => by
      simp only [hφ, ind, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₁))
    simp [hφ, ind, hx₁]
  have hψ0 : 0 < fourier ψ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ ψ x * chi ∅ x := fun x _ => by
      simp only [hψ, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₀))
    simp [hψ, hx₀]
  have := mul_pos (two_pow_card_pos (ι := κ)) (mul_pos hφ0 hψ0)
  rw [← h] at this
  exact lt_irrefl 0 this

/-- The indices of the equations of `A` are relevant on both sides of `x_a x_b`. -/
lemma notMem_onlyOn_of_mem_eqIdx {a b : κ} (hja : j ≠ a) (hjb : j ≠ b)
    (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ) {p : κ}
    (hp : p ∈ eqIdx (supp (deriv j (toReal g)))) : p ∉ onlyOn g a b ε := by
  by_cases hpa : p = a
  · rw [hpa]
    exact notMem_onlyOn_left g a b ε
  by_cases hpb : p = b
  · rw [hpb]
    exact notMem_onlyOn_right g a b ε
  obtain ⟨q, hqp, hl⟩ := mem_eqIdx.mp hp
  obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl (-ε)
  have hfl : deriv j (toReal g) (flip p x) = 0 := by
    by_contra h
    have := hl _ (mem_supp.mpr h) _ hx
    rw [flip_at_self, flip_at_ne hqp, neg_mul] at this
    exact units_ne_neg_self _ this.symm
  have hne : deriv j (toReal g) (flip p x) ≠ deriv j (toReal g) x := by
    rw [hfl]
    exact (mem_supp.mp hx).symm
  have hrel : p ∈ relSet (onSide a b (-ε) g) :=
    rel_onSide_deriv_subset g hja hjb (-ε) (mem_rel_onSide_of_flip _ hpa hpb hxε hne)
  simp only [onlyOn, mem_sdiff]
  exact fun h => h.1.2 hrel

/-- **The doubled flat.** For an optimal pair with `c` equations and `a, b` not linked, the
doubled derivative again has `c` equations, and a character of old indices avoiding `a, b` which
is constant on the new flat gives `w_T` or `w_T x_a x_b` constant on `A`. -/
theorem dbl_flat (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {a b : κ} (hab : a ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (hnl : ¬ Linked (supp (deriv j (toReal g))) a b) (ε : ℤˣ)
    (hG : IsOpt cfg (dbl a b ε (onlyOn g a b ε) g) (Sum.inl j)) :
    eqCount (supp (deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g)))) = cfg.cval ∧
    ∀ T : Finset κ, a ∉ T → b ∉ T →
      ConstOn (T.map Function.Embedding.inl)
        (hull (supp (deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g))))) →
      ConstOn T (hull (supp (deriv j (toReal g)))) ∨
        ConstOn (insert a (insert b T)) (hull (supp (deriv j (toReal g)))) := by
  have haV : a ∉ onlyOn g a b ε := notMem_onlyOn_left g a b ε
  have hbV : b ∉ onlyOn g a b ε := notMem_onlyOn_right g a b ε
  have hjV : j ∉ onlyOn g a b ε := notMem_onlyOn_of_not_linked hab hja hjb hnl ε
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε (onlyOn g a b ε) g)) =
      dbl a b ε (onlyOn g a b ε) (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hle : eqCount (supp (dbl a b ε (onlyOn g a b ε) (deriv j (toReal g)))) ≤ cfg.cval := by
    have := hG.eqCount_le
    rwa [hderiv] at this
  rw [hderiv]
  set V := onlyOn g a b ε with hV
  set φ := deriv j (toReal g) with hφ
  have hXne : (supp φ).Nonempty := by
    obtain ⟨x, hx, -⟩ := exists_side_of_not_linked hnl ε
    exact ⟨x, hx⟩
  have hlift : ∀ z ∈ (hull (supp φ)).filter (fun x => x a * x b = ε),
      (Sum.elim z (fun _ => (1 : ℤˣ)) : κ ⊕ V → ℤˣ) ∈ supp (dbl a b ε V (indS (hull (supp φ)))) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    refine mem_supp_dbl_iff.mpr ?_
    rw [supp_indS, dpt, ite_eq_left (by simpa using hz2)]
    simpa using hz1
  have hX'ne : (supp (dbl a b ε V φ)).Nonempty := by
    obtain ⟨x, hx, hxε⟩ := exists_side_of_not_linked hnl ε
    refine ⟨Sum.elim x (fun _ => (1 : ℤˣ)), mem_supp_dbl_iff.mpr ?_⟩
    rw [dpt, ite_eq_left (by simpa using hxε)]
    simpa using hx
  have hsub := hull_supp_dbl_subset
    (fun p hp => notMem_onlyOn_of_mem_eqIdx (g := g) hja hjb hnl ε hp) hX'ne
  set L := supp (dbl a b ε V (indS (hull (supp φ)))) with hL
  have hLcard : L.card * 2 ^ cfg.cval = 2 ^ Fintype.card (κ ⊕ V) := by
    have h1 := card_supp_dbl (indS (hull (supp φ))) hab ε haV hbV
    rw [supp_indS] at h1
    have h2 := card_hull_side_mul_two hnl ε
    have h3 := card_hull_mul hXne
    rw [heq] at h3
    have h1' : L.card = 2 ^ V.card * (hull (supp φ)).card := by
      have : (L.card : ℝ) = 2 ^ V.card * (hull (supp φ)).card := by
        rw [h1, ← h2]
        push_cast
        ring
      exact_mod_cast this
    rw [h1', mul_assoc, h3, Fintype.card_sum, Fintype.card_coe, pow_add, mul_comm]
  have hX'card := card_hull_mul hX'ne
  have hcard_le : L.card ≤ (hull (supp (dbl a b ε V φ))).card := by
    have : L.card * 2 ^ eqCount (supp (dbl a b ε V φ)) ≤
        (hull (supp (dbl a b ε V φ))).card * 2 ^ eqCount (supp (dbl a b ε V φ)) := by
      rw [hX'card, ← hLcard]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hle)
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hEq : hull (supp (dbl a b ε V φ)) = L := eq_of_subset_of_card_le hsub hcard_le
  refine ⟨?_, fun T haT hbT hT => ?_⟩
  · have h1 : L.card * 2 ^ eqCount (supp (dbl a b ε V φ)) = L.card * 2 ^ cfg.cval := by
      rw [← hEq] at hLcard ⊢
      rw [hX'card, hLcard]
    have hLpos : 0 < L.card := by
      rw [← hEq]
      exact card_pos.mpr (hX'ne.mono (subset_hull _))
    exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left hLpos h1)
  · refine constOn_or_of_side (isFlat_hull hXne) hab (by rwa [linked_hull_iff hXne]) ε haT hbT ?_
    have hchi : ∀ z : κ → ℤˣ, chi (T.map Function.Embedding.inl)
        (Sum.elim z (fun _ => (1 : ℤˣ)) : κ ⊕ V → ℤˣ) = chi T z := by
      intro z
      simp [chi, prod_map]
    intro x hx x' hx'
    have := hT _ (hEq ▸ hlift x hx) _ (hEq ▸ hlift x' hx')
    rwa [hchi, hchi] at this

/-- **Lemma 6, first assertion.** If `D_y g` vanishes off a flat `B` not using `j, y`, then
`𝔼 I χ_S = 0` for every mask whose character is constant on `B` but not on `A`, where `I` is the
indicator of `{D_j g ≠ 0}` and `A` its hull. -/
theorem fourier_ind_eq_zero (n : ℕ) :
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j y : κ)
      (B : Finset (κ → ℤˣ)) (S : Finset κ), S.card = n → IsOpt cfg g j →
      eqCount (supp (deriv j (toReal g))) = cfg.cval → y ∈ relSet g →
      y ∉ rel (deriv j (toReal g)) → IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → ConstOn S B →
      ¬ ConstOn S (hull (supp (deriv j (toReal g)))) →
      fourier (ind (deriv j (toReal g))) S = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ _ _ g j y B S hSn hg heq hy hyj hB hjB hyB hvan hconst hnA
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hnA fun x _ x' _ => by rw [chi_empty, chi_empty]
  obtain ⟨a, haS, b, hbS, hab, hlink⟩ := exists_linked_of_constOn hB hconst hSne
  have haE : a ∈ eqIdx B := mem_eqIdx.mpr ⟨b, Ne.symm hab, hlink⟩
  have hbE : b ∈ eqIdx B := mem_eqIdx.mpr ⟨a, hab, hlink.symm⟩
  have hja : j ≠ a := fun h => hjB (h ▸ haE)
  have hjb : j ≠ b := fun h => hjB (h ▸ hbE)
  have hya : y ≠ a := fun h => hyB (h ▸ haE)
  have hyb : y ≠ b := fun h => hyB (h ▸ hbE)
  obtain ⟨x₀, hx₀⟩ := hB.1
  set ε := x₀ a * x₀ b with hε
  have hBε : ∀ x ∈ B, x a * x b = ε := fun x hx => hlink x hx x₀ hx₀
  have hyV : y ∈ onlyOn g a b ε := mem_onlyOn_of_vanish g hab hya hyb hy hvan hBε
  set T := S \ {a, b} with hT
  have hTa : a ∉ T := by simp [hT]
  have hTb : b ∉ T := by simp [hT]
  have hS_eq : S = insert a (insert b T) := by
    ext c
    simp only [hT, mem_insert, mem_sdiff, mem_singleton, not_or]
    constructor
    · intro hc
      by_cases hca : c = a
      · exact Or.inl hca
      · by_cases hcb : c = b
        · exact Or.inr (Or.inl hcb)
        · exact Or.inr (Or.inr ⟨hc, hca, hcb⟩)
    · rintro (rfl | rfl | ⟨hc, -⟩)
      · exact haS
      · exact hbS
      · exact hc
  have hTcard : T.card < n := by
    have h1 : S.card = T.card + 2 := by
      rw [hS_eq, card_insert_of_notMem (by simp [hab, hTa]), card_insert_of_notMem hTb]
    omega
  have hsd : symmDiff S {a, b} = T := by
    ext c
    simp only [mem_symmDiff, hT, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · rcases h1 with rfl | rfl
        · exact absurd haS h2
        · exact absurd hbS h2
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, h2⟩
  have hSsd : symmDiff T {a, b} = S := by
    rw [← hsd, symmDiff_symmDiff_cancel_right]
  have hTconst : ConstOn T B := by
    rw [← hsd]
    exact hconst.symmDiff ((constOn_pair_iff hab).mpr hlink)
  have hXne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  by_cases hlX : Linked (supp (deriv j (toReal g))) a b
  · -- the product `x_a x_b` is constant on `A`
    have hpairA : ConstOn {a, b} (hull (supp (deriv j (toReal g)))) :=
      (constOn_pair_iff hab).mpr ((linked_hull_iff hXne).mpr hlX)
    have hTnA : ¬ ConstOn T (hull (supp (deriv j (toReal g)))) := by
      intro h
      apply hnA
      rw [← hSsd]
      exact h.symmDiff hpairA
    have h1 := ih T.card hTcard g j y B T rfl hg heq hy hyj hB hjB hyB hvan hTconst hTnA
    obtain ⟨x₁, hx₁⟩ := hXne
    have hτ : ∀ x, deriv j (toReal g) x ≠ 0 → chi {a, b} x = sgn (x₁ a * x₁ b) := fun x hx => by
      rw [chi_pair hab, hlX x (mem_supp.mpr hx) x₁ hx₁]
    rw [← hSsd, symmDiff_comm, fourier_ind_symmDiff _ {a, b} T _ hτ, h1, mul_zero]
  have hneV : (onlyOn g a b 1).Nonempty ∨ (onlyOn g a b (-1)).Nonempty := by
    rcases Int.units_eq_one_or ε with h | h
    · exact Or.inl ⟨y, h ▸ hyV⟩
    · exact Or.inr ⟨y, h ▸ hyV⟩
  obtain ⟨hpair, hGopt⟩ := dbl_setup hg hab hja hjb hlX hneV
  by_cases hTA : ConstOn T (hull (supp (deriv j (toReal g))))
  · -- `w_T` is constant on `A`: use `𝔼 I χ_{ab} = 0`
    obtain ⟨x₁, hx₁⟩ := hXne
    have hτ : ∀ x, deriv j (toReal g) x ≠ 0 → chi T x = chi T x₁ := fun x hx =>
      hTA x (subset_hull _ (mem_supp.mpr hx)) x₁ (subset_hull _ hx₁)
    rw [← hSsd, fourier_ind_symmDiff _ T {a, b} _ hτ, hpair, mul_zero]
  have h1 : fourier (ind (deriv j (toReal g))) T = 0 :=
    ih T.card hTcard g j y B T rfl hg heq hy hyj hB hjB hyB hvan hTconst hTA
  have hG := hGopt ε
  obtain ⟨heq', hflat⟩ := dbl_flat heq hab hja hjb hlX ε hG
  set V := onlyOn g a b ε with hV
  have haV : a ∉ V := notMem_onlyOn_left g a b ε
  have hbV : b ∉ V := notMem_onlyOn_right g a b ε
  have hjV : j ∉ V := notMem_onlyOn_of_not_linked hab hja hjb hlX ε
  have hyG : (Sum.inl y : κ ⊕ V) ∈ relSet (dbl a b ε V g) :=
    (inl_mem_relSet_dbl_of_ne g hab ε haV hbV hya hyb).mpr (onlyOn_subset g a b ε hyV)
  have hderiv : deriv (Sum.inl j) (toReal (dbl a b ε V g)) = dbl a b ε V (deriv j (toReal g)) := by
    rw [toReal_dbl, deriv_dbl_inl _ ε _ hja hjb hjV]
  have hyjG : (Sum.inl y : κ ⊕ V) ∉ rel (deriv (Sum.inl j) (toReal (dbl a b ε V g))) := by
    rw [hderiv]
    intro h
    exact hyj (mem_rel_of_mem_rel_onSide _ ε hya hyb
      (mem_rel_onSide_of_inl _ hab ε haV hbV hya hyb h))
  have hT'nA : ¬ ConstOn (T.map Function.Embedding.inl)
      (hull (supp (deriv (Sum.inl j) (toReal (dbl a b ε V g))))) := by
    intro h
    rcases hflat T hTa hTb h with h' | h'
    · exact hTA h'
    · apply hnA
      rw [hS_eq]
      exact h'
  have h2 := ih T.card hTcard (dbl a b ε V g) (Sum.inl j) (Sum.inl y) (liftB V B)
    (T.map Function.Embedding.inl) (card_map _) hG heq' hyG hyjG (isFlat_liftB V hB)
    (inl_notMem_eqIdx_liftB hB.1 hjB) (inl_notMem_eqIdx_liftB hB.1 hyB)
    (deriv_dbl_vanish g ε haV hbV hyV hvan) (constOn_liftB hTconst) hT'nA
  rw [hderiv, ind_dbl] at h2
  rw [hS_eq]
  by_cases hTV : Disjoint T V
  · rw [fourier_dbl_of_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sgn_ne_zero ε)
  · rw [fourier_dbl_of_not_disjoint _ hab ε haV hbV hTa hTb hTV, h1, zero_add] at h2
    have h3 : sgn ε * fourier (ind (deriv j (toReal g))) (insert a (insert b T)) = 0 := by
      linarith
    exact (mul_eq_zero.mp h3).resolve_left (sgn_ne_zero ε)

lemma fourier_indS_empty_pos {A : Finset (κ → ℤˣ)} (hA : A.Nonempty) : 0 < fourier (indS A) ∅ := by
  rw [fourier]
  refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
  obtain ⟨x₀, hx₀⟩ := hA
  have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ indS A x * chi ∅ x := fun x _ => by
    simp only [indS, chi_empty, mul_one]
    split_ifs <;> norm_num
  refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₀))
  simp [indS, hx₀]

lemma fourier_indS_of_not_constOn {A : Finset (κ → ℤˣ)} (hA : IsFlat A) {S : Finset κ}
    (hS : ¬ ConstOn S A) : fourier (indS A) S = 0 := by
  have hsum : ∑ x, indS A x * chi S x = ∑ x ∈ A, chi S x := by
    simp only [indS, ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  rw [fourier, hsum, sum_chi_eq_zero_of_not_constOn hA hS, mul_zero]

lemma symmDiff_empty' (S : Finset κ) : symmDiff S (∅ : Finset κ) = S := by
  ext c
  simp [mem_symmDiff]

/-- **Lemma 6, first assertion, consequence.** If `D_y g` vanishes off a flat `B` not using
`j, y` and `B` meets `A`, then `B` meets `{D_j g ≠ 0}`: indeed `𝔼(I 1_B) = (𝔼 I) P(B | A)`. -/
theorem exists_mem_supp (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {y : κ} (hy : y ∈ relSet g)
    (hyj : y ∉ rel (deriv j (toReal g))) {B : Finset (κ → ℤˣ)} (hB : IsFlat B)
    (hjB : j ∉ eqIdx B) (hyB : y ∉ eqIdx B) (hvan : ∀ x, x ∉ B → deriv y (toReal g) x = 0)
    (hAB : ∃ x ∈ B, x ∈ hull (supp (deriv j (toReal g)))) :
    ∃ x ∈ B, deriv j (toReal g) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hXne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  have hAflat := isFlat_hull hXne
  set A := hull (supp (deriv j (toReal g))) with hA
  set φ := ind (deriv j (toReal g)) with hφ
  have hlhs : ∑ x, φ x * indS B x = 0 := sum_eq_zero fun x _ => by
    by_cases hx : x ∈ B
    · simp [hφ, ind, hcon x hx]
    · simp [indS, hx]
  obtain ⟨x₁, hx₁⟩ := hXne
  have hα0 := fourier_indS_empty_pos hAflat.1
  have hφ0 : 0 < fourier φ ∅ := by
    rw [fourier]
    refine mul_pos (inv_pos.mpr two_pow_card_pos) ?_
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ φ x * chi ∅ x := fun x _ => by
      simp only [hφ, ind, chi_empty, mul_one]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₁))
    simp [hφ, ind, mem_supp.mp hx₁]
  have hindA : ind (indS A) = indS A := funext fun x => by
    by_cases hx : x ∈ A <;> simp [ind, indS, hx]
  have hkey : ∀ S, fourier φ S * fourier (indS B) S =
      (fourier φ ∅ / fourier (indS A) ∅) * (fourier (indS A) S * fourier (indS B) S) := by
    intro S
    by_cases hSA : ConstOn S A
    · have h1 := fourier_ind_symmDiff (deriv j (toReal g)) S ∅ (chi S x₁) fun x hx =>
        hSA x (subset_hull _ (mem_supp.mpr hx)) x₁ (subset_hull _ hx₁)
      have h2 := fourier_ind_symmDiff (indS A) S ∅ (chi S x₁) fun x hx =>
        hSA x (by by_contra h; simp [indS, h] at hx) x₁ (subset_hull _ hx₁)
      rw [symmDiff_empty'] at h1 h2
      rw [hindA] at h2
      rw [hφ, h1, h2]
      field_simp
    · rw [fourier_indS_of_not_constOn hAflat hSA, zero_mul, mul_zero]
      by_cases hSB : ConstOn S B
      · rw [hφ, fourier_ind_eq_zero S.card g j y B S rfl hg heq hy hyj hB hjB hyB hvan hSB hSA,
          zero_mul]
      · rw [fourier_indS_of_not_constOn hB hSB, mul_zero]
  have h := sum_mul_eq φ (indS B)
  have h' := sum_mul_eq (indS A) (indS B)
  rw [sum_congr rfl fun S _ => hkey S, ← mul_sum] at h
  have hαψ : 0 < ∑ x, indS A x * indS B x := by
    obtain ⟨x₂, hx₂B, hx₂A⟩ := hAB
    have hnn : ∀ x ∈ (univ : Finset (κ → ℤˣ)), 0 ≤ indS A x * indS B x := fun x _ => by
      simp only [indS]
      split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ x₂))
    simp [indS, hx₂A, hx₂B]
  have hpos : 0 < ∑ x, φ x * indS B x := by
    rw [h, mul_left_comm, ← h']
    exact mul_pos (div_pos hφ0 hα0) hαψ
  linarith

/-- **Lemma 6, second assertion, from the first.** A relevant variable outside `{j} ∪ R(D_j g)`
contributes at least `5/4` in expectation to `2^d w_y` of the sections over `R(D_j g)`, provided
every flat `B` not using `j, y` off which `D_y g` vanishes meets `{D_j g ≠ 0}`. -/
theorem weight_bound_of_key (hS : FirstFailure k) (hg : IsOpt cfg g j) {y : κ}
    (hy : y ∈ exterior g j)
    (hkey : ∀ B : Finset (κ → ℤˣ), IsFlat B → j ∉ eqIdx B → y ∉ eqIdx B →
      (∀ x, x ∉ B → deriv y (toReal g) x = 0) → ∃ x ∈ B, deriv j (toReal g) x ≠ 0) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  have hyrel : y ∈ relSet g := by
    simp only [exterior, mem_sdiff] at hy
    exact hy.1
  have hyj : y ≠ j := by
    simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
    exact hy.2.1
  have hyH : y ∉ nbr g j := by
    simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
    exact hy.2.2
  have hjH : j ∉ nbr g j := fun h => (mem_nbr.mp h).1 rfl
  obtain ⟨a₀, ha₀⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
  have hdegS : ∀ a, DegLE (toReal (sect g (nbr g j) a)) k :=
    degLE_sect g hS.one_le hg.1 j ha₀
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := two_pow_card_pos
  have hw0 : ∀ a, 0 ≤ (2 : ℝ) ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := fun a =>
    mul_nonneg (by positivity) (weight_nonneg _ y)
  have hsub : ∀ X : Finset (κ → ℤˣ), ∑ a ∈ X, (2 : ℝ) ^ (k + 1) *
      weight (toReal (sect g (nbr g j) a)) y ≤
        ∑ a, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := fun X =>
    sum_le_sum_of_subset_of_nonneg (subset_univ X) fun a _ _ => hw0 a
  -- a mask of maximal size containing `y` with a nonzero section coefficient
  set 𝒱 := univ.filter fun V : Finset κ => y ∈ V ∧ ∃ a, secCoef g (nbr g j) V a ≠ 0 with h𝒱
  have h𝒱ne : 𝒱.Nonempty := by
    obtain ⟨S₀, hyS₀, hS₀⟩ := (isRel_iff_fourier g y).mp (mem_relSet.mp hyrel)
    refine ⟨S₀ \ nbr g j, mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hyS₀, hyH⟩, ?_⟩⟩
    rw [← fourier_secCoef g (nbr g j) S₀] at hS₀
    exact exists_ne_zero_of_fourier_ne_zero hS₀
  obtain ⟨V, hV, hVmax⟩ := exists_max_image 𝒱 card h𝒱ne
  obtain ⟨hyV, a₁, ha₁⟩ := (mem_filter.mp hV).2
  have hloc_le : ∀ a, localDeg (toReal (sect g (nbr g j) a)) y ≤ V.card := fun a =>
    localDeg_le fun W hyW hW => hVmax W (mem_filter.mpr ⟨mem_univ _, hyW, a, hW⟩)
  have hw_eq : ∀ a, secCoef g (nbr g j) V a ≠ 0 →
      weight (toReal (sect g (nbr g j) a)) y = (1 / 2 : ℝ) ^ V.card := by
    intro a ha
    have hocc : Occurs (toReal (sect g (nbr g j) a)) y := ⟨V, hyV, ha⟩
    rw [weight_of_occurs hocc, le_antisymm (hloc_le a) (le_localDeg hyV ha)]
  have hmk : V.card ≤ k := (le_localDeg hyV ha₁).trans (localDeg_le_of_degLE (hdegS a₁) y)
  have hdegV : DegLE (secCoef g (nbr g j) V) (k + 1 - V.card) := degLE_secCoef g hg.1 _ V
  have h2u : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ V.card = 2 ^ (k + 1 - V.card) := by
    have : k + 1 = (k + 1 - V.card) + V.card := by omega
    rw [this, pow_add, one_div_pow, mul_assoc, mul_one_div_cancel (pow_ne_zero _ two_ne_zero),
      mul_one, Nat.add_sub_cancel]
  set Bset := univ.filter fun a => secCoef g (nbr g j) V a ≠ 0 with hBset
  have ha₁B : a₁ ∈ Bset := mem_filter.mpr ⟨mem_univ _, ha₁⟩
  have hsumB : ∑ a ∈ Bset, (2 : ℝ) ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y =
      (Bset.card : ℝ) * 2 ^ (k + 1 - V.card) := by
    rw [sum_congr rfl fun a ha => by rw [hw_eq a (mem_filter.mp ha).2, h2u], sum_const,
      nsmul_eq_mul]
  rcases support_gap hdegV ha₁ with hmin | hgap
  swap
  · have hgap' : (5 : ℝ) * 2 ^ Fintype.card κ ≤ 4 * (2 ^ (k + 1 - V.card) * Bset.card) := by
      exact_mod_cast hgap
    have := hsub Bset
    rw [hsumB] at this
    linarith
  -- the extremal case: the support of the coefficient is a flat
  have hmin' : (2 : ℝ) ^ (k + 1 - V.card) * Bset.card = 2 ^ Fintype.card κ := by
    exact_mod_cast hmin
  have : Nonempty κ := ⟨j⟩
  have hparV : ∀ a, secCoef g (nbr g j) V (fun l => -a l) ≠ 0 ↔ secCoef g (nbr g j) V a ≠ 0 := by
    intro a
    rw [secCoef_neg g hg.1 (fun S hS => parity_of_maximizer hg.1 hg.2.1 hS)]
    constructor
    · intro h h'
      apply h
      rw [h', mul_zero]
    · intro h
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h
  obtain ⟨c, Bs, ε, rep, C, hC, -, -, -, hφ⟩ := minSupport_structure_of_parity hdegV hmin hparV
  have hmemB : ∀ a, a ∈ Bset ↔ InBlockFlat ∅ c Bs ε a := by
    intro a
    rw [mem_filter, hφ a]
    simp only [mem_univ, true_and]
    constructor
    · intro h
      by_contra h'
      rw [ite_eq_right h'] at h
      exact h rfl
    · intro h
      rw [ite_eq_left h]
      exact mul_ne_zero hC (prod_ne_zero_iff.mpr fun B _ => pow_ne_zero _ (sgn_ne_zero _))
  have hBflat : IsFlat Bset := by
    refine ⟨⟨a₁, ha₁B⟩, Subset.antisymm (fun z hz => ?_) (subset_hull _)⟩
    rw [hmemB]
    refine ⟨fun l hl => absurd hl (notMem_empty l), fun B hB l hl l' hl' => ?_⟩
    have hlink : Linked Bset l l' := by
      intro x hx x' hx'
      have h1 := ((hmemB x).mp hx).2 B hB l hl l' hl'
      have h2 := ((hmemB x').mp hx').2 B hB l hl l' hl'
      rw [units_mul_eq_mul_iff] at h1 h2
      rw [← h1, ← h2]
    have h1 := ((hmemB a₁).mp ha₁B).2 B hB l hl l' hl'
    rw [units_mul_eq_mul_iff] at h1 ⊢
    rw [h1]
    exact (mem_hull.mp hz l l' hlink a₁ ha₁B).symm
  have hE : ∀ p, p ∈ eqIdx Bset → p ∈ nbr g j := by
    intro p hp
    by_contra hpH
    obtain ⟨q, hqp, hl⟩ := mem_eqIdx.mp hp
    have hfl : flip p a₁ ∈ Bset := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [secCoef_congr g _ V (a' := a₁) (fun l hl => flip_at_ne (fun h : l = p => hpH (h ▸ hl)) a₁)]
      exact ha₁
    have := hl _ hfl _ ha₁B
    rw [flip_at_self, flip_at_ne hqp, neg_mul] at this
    exact units_ne_neg_self _ this.symm
  have hjE : j ∉ eqIdx Bset := fun h => hjH (hE j h)
  have hyE : y ∉ eqIdx Bset := fun h => hyH (hE y h)
  by_cases hcase : ∀ x, x ∉ Bset → deriv y (toReal g) x = 0
  · exfalso
    obtain ⟨x, hxB, hx⟩ := hkey Bset hBflat hjE hyE hcase
    have h0 : secCoef g (nbr g j) V x = 0 := by
      rw [secCoef, fourier_sect_active g j hx V, ite_eq_right]
      intro hVj
      rw [hVj, mem_singleton] at hyV
      exact hyj hyV
    exact (mem_filter.mp hxB).2 h0
  push Not at hcase
  obtain ⟨x₀, hx₀B, hx₀⟩ := hcase
  -- a violated equation
  have hx₀hull : x₀ ∉ hull Bset := by
    rw [hBflat.2]
    exact hx₀B
  rw [mem_hull] at hx₀hull
  push Not at hx₀hull
  obtain ⟨p, q, hpq, x₁, hx₁, hne⟩ := hx₀hull
  have hpq' : p ≠ q := by
    intro h
    apply hne
    rw [h, Int.units_mul_self, Int.units_mul_self]
  have hpH : p ∈ nbr g j := hE p (mem_eqIdx.mpr ⟨q, Ne.symm hpq', hpq⟩)
  have hqH : q ∈ nbr g j := hE q (mem_eqIdx.mpr ⟨p, hpq', hpq.symm⟩)
  have hyp : y ≠ p := fun h => hyH (h ▸ hpH)
  have hyq : y ≠ q := fun h => hyH (h ▸ hqH)
  set σ := x₁ p * x₁ q with hσ
  have hσB : ∀ x ∈ Bset, x p * x q = σ := fun x hx => hpq x hx x₁ hx₁
  have hx₀σ : x₀ p * x₀ q = -σ := Int.units_ne_iff_eq_neg.mp hne
  -- the restriction to the side `x_p x_q = -σ`
  set g' := onSide p q (-σ) (toReal g) with hg'
  have hdeg' : DegLE g' (k + 1) := hg.1.comp_of_degLE_chi _ (degLE_chi_update p q (-σ))
  have hyrel' : y ∈ rel g' := by
    have h1 := (deriv_ne_zero_iff_flip g y x₀).mp hx₀
    have hside : flip y x₀ p * flip y x₀ q = -σ := by
      rw [flip_at_ne (Ne.symm hyp), flip_at_ne (Ne.symm hyq), hx₀σ]
    refine mem_rel_of_flip (x := x₀) ?_
    rw [hg', onSide_of_mul_eq _ hside, onSide_of_mul_eq _ hx₀σ]
    intro h
    exact h1 (sgn_injective h)
  have hwy : (1 / 2 : ℝ) ^ (k + 1) ≤ weight g' y := by
    rw [weight_of_occurs (mem_rel_iff_occurs.mp hyrel')]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (localDeg_le_of_degLE hdeg' y)
  have hres := weight_le_avg_restrict g' (nbr g j) hyH
  have hsect : ∀ a, (fun x => g' (glue (nbr g j) a x)) =
      toReal (sect g (nbr g j) (Function.update a p (-σ * a q))) := by
    intro a
    funext x
    rw [hg', toReal_sect]
    simp only [onSide]
    rw [glue_eqOn _ a x q hqH, glue_update_of_mem hpH]
  simp only [hsect] at hres
  have hτ : ∑ a, weight (toReal (sect g (nbr g j) (Function.update a p (-σ * a q)))) y =
      2 * ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y :=
    sum_update_side (fun a => weight (toReal (sect g (nbr g j) a)) y) hpq' (-σ)
  rw [hτ] at hres
  have hdisj : Disjoint Bset (univ.filter fun a : κ → ℤˣ => a p * a q = -σ) := by
    rw [disjoint_left]
    intro a ha ha'
    have h1 := hσB a ha
    rw [(mem_filter.mp ha').2] at h1
    exact units_ne_neg_self σ h1.symm
  have hunion := hsub (Bset ∪ univ.filter fun a : κ → ℤˣ => a p * a q = -σ)
  rw [sum_union hdisj, hsumB, ← mul_sum] at hunion
  have hkey : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ Fintype.card κ ≤
      2 * ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y :=
    (mul_le_mul_of_nonneg_right hwy hpos.le).trans hres
  have h2d : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (2 : ℝ) ^ Fintype.card κ ≤ 2 * (2 ^ (k + 1) *
      ∑ a ∈ univ.filter (fun a : κ → ℤˣ => a p * a q = -σ),
        weight (toReal (sect g (nbr g j) a)) y) := by
    have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    rw [← mul_assoc, h2d, one_mul] at this
    linarith
  rw [mul_comm (Bset.card : ℝ), hmin'] at hunion
  linarith

lemma notMem_rel_deriv_of_exterior {y : κ} (hy : y ∈ exterior g j) :
    y ∈ relSet g ∧ y ∉ rel (deriv j (toReal g)) := by
  simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
  refine ⟨hy.1, ?_⟩
  rw [rel_deriv_eq_nbr]
  exact hy.2.2

/-- **Lemma 6, second assertion, for `c = 0`.** -/
theorem weight_bound_c0 (hS : FirstFailure k) (hc : cfg.cval = 0) (hg : IsOpt cfg g j) {y : κ}
    (hy : y ∈ exterior g j) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  obtain ⟨hyrel, hyj⟩ := notMem_rel_deriv_of_exterior hy
  exact weight_bound_of_key hS hg hy fun B hB hjB hyB hvan =>
    exists_mem_supp_c0 hc hg hyrel hyj hB hjB hyB hvan

/-- **Lemma 6, second assertion.** If `y ∉ {j} ∪ R(D_j g)` is relevant for the restriction of `g`
to `A`, fixing `R(D_j g)` gives an expectation of at least `5/4` for `2^d w_y`. -/
theorem weight_bound (hS : FirstFailure k) (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) {y : κ} (hy : y ∈ exterior g j)
    (hyA : ∃ x ∈ hull (supp (deriv j (toReal g))), deriv y (toReal g) x ≠ 0) :
    5 * (2 : ℝ) ^ Fintype.card κ ≤
      4 * ∑ a : κ → ℤˣ, 2 ^ (k + 1) * weight (toReal (sect g (nbr g j) a)) y := by
  obtain ⟨hyrel, hyj⟩ := notMem_rel_deriv_of_exterior hy
  refine weight_bound_of_key hS hg hy fun B hB hjB hyB hvan =>
    exists_mem_supp hg heq hyrel hyj hB hjB hyB hvan ?_
  obtain ⟨x, hxA, hx⟩ := hyA
  refine ⟨x, ?_, hxA⟩
  by_contra hxB
  exact hx (hvan x hxB)

/-- **The count for `c = 0`.** `5 (N - h - 1) ≤ 8 R_k (1 - r / 2^k)` with `h = |R(D_i f)|`. -/
theorem count_c0 (hS : FirstFailure k) (hc : cfg.cval = 0) :
    5 * ((R (k + 1) : ℝ) - (nbr cfg.f cfg.i).card - 1) ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) := by
  have hg := isOpt_self cfg hS
  set n := Fintype.card (Fin cfg.n) with hn
  have hpos : (0 : ℝ) < 2 ^ n := two_pow_card_pos
  have hY : ((exterior cfg.f cfg.i).card : ℝ) + (nbr cfg.f cfg.i).card + 1 = R (k + 1) := by
    have := card_exterior cfg.f cfg.irel
    rw [cfg.card_rel] at this
    exact_mod_cast this
  obtain ⟨a₀, ha₀⟩ := (isRel_iff_exists_deriv cfg.f cfg.i).mp (mem_relSet.mp cfg.irel)
  -- the upper bound on each section
  have hup : ∀ a : Fin cfg.n → ℤˣ, ∑ y ∈ exterior cfg.f cfg.i,
      weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y ≤
        (R k : ℝ) / 2 ^ k - (R k : ℝ) / 2 ^ k *
          (if deriv cfg.i (toReal cfg.f) a ≠ 0 then 1 else 0) := by
    intro a
    by_cases ha : deriv cfg.i (toReal cfg.f) a ≠ 0
    · rw [ite_eq_left ha, mul_one, sub_self]
      refine le_of_eq (sum_eq_zero fun y hy => weight_sect_active cfg.f cfg.i ha ?_)
      simp only [exterior, mem_sdiff, mem_insert, not_or] at hy
      exact hy.2.1
    · rw [ite_eq_right ha, mul_zero, sub_zero]
      refine le_trans ?_ (potential_le_R _ (degLE_sect cfg.f hS.one_le cfg.deg cfg.i ha₀ a))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => weight_nonneg _ y
  have hact : ∑ a : Fin cfg.n → ℤˣ, (if deriv cfg.i (toReal cfg.f) a ≠ 0 then (1 : ℝ) else 0) =
      cfg.rval / 2 ^ k * 2 ^ n := by
    rw [← natCast_card_filter, BadConfig.rval]
    have : (univ.filter fun a => deriv cfg.i (toReal cfg.f) a ≠ 0) =
        supp (deriv cfg.i (toReal cfg.f)) := rfl
    rw [this, infl]
    field_simp
    rfl
  have hsum : ∑ y ∈ exterior cfg.f cfg.i, ∑ a : Fin cfg.n → ℤˣ,
      (2 : ℝ) ^ (k + 1) * weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y ≤
        2 ^ (k + 1) * ((R k : ℝ) / 2 ^ k * 2 ^ n - (R k : ℝ) / 2 ^ k * (cfg.rval / 2 ^ k * 2 ^ n)) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun a _ => hup a).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, hact, sum_const, card_univ, card_cube, nsmul_eq_mul]
    push_cast
    ring
  have hlow : ((exterior cfg.f cfg.i).card : ℝ) * (5 * 2 ^ n) ≤
      4 * ∑ y ∈ exterior cfg.f cfg.i, ∑ a : Fin cfg.n → ℤˣ,
        (2 : ℝ) ^ (k + 1) * weight (toReal (sect cfg.f (nbr cfg.f cfg.i) a)) y := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => weight_bound_c0 hS hc hg hy
  have hk : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hmain : ((exterior cfg.f cfg.i).card : ℝ) * (5 * 2 ^ n) ≤
      8 * R k * (1 - cfg.rval / 2 ^ k) * 2 ^ n := by
    refine hlow.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (le_of_eq ?_))
    rw [hk]
    field_simp
    ring
  have h5 : ((exterior cfg.f cfg.i).card : ℝ) * 5 ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) := by
    have := (mul_le_mul_iff_of_pos_right hpos).mp (by linarith [hmain] :
      ((exterior cfg.f cfg.i).card : ℝ) * 5 * 2 ^ n ≤ 8 * R k * (1 - cfg.rval / 2 ^ k) * 2 ^ n)
    exact this
  linarith

/-- With no equations the parameter function is `D_i f` itself. -/
lemma hval_eq_of_cval_eq_zero (hc : cfg.cval = 0) :
    cfg.hval = (nbr cfg.f cfg.i).card := by
  have hE : ∀ a, a ∉ eqIdx cfg.Aset := by
    intro a ha
    rw [BadConfig.Aset, eqIdx_hull cfg.derivSupp_nonempty] at ha
    obtain ⟨b, hba, hl⟩ := mem_eqIdx.mp ha
    exact not_linked_of_eqCount_eq_zero hc (Ne.symm hba) hl
  have hrep : ∀ a, rep cfg.Aset a = a := fun a => rep_eq_self_of_notMem_eqIdx (hE a)
  have hsign : ∀ a, relSign cfg.Aset a = 1 := by
    intro a
    unfold relSign
    split_ifs with h
    · rw [hrep a, Int.units_mul_self]
    · rfl
  have hlift : ∀ x, lift cfg.Aset x = x := fun x => funext fun a => by
    simp only [lift, hsign a, hrep a, one_mul]
  have hu : ∀ x, uFlat cfg.Aset x = 1 := by
    intro x
    unfold uFlat
    have : (univ.filter fun b => rep cfg.Aset b ≠ b) = ∅ :=
      filter_eq_empty_iff.mpr fun b _ => by rw [hrep b]; exact fun h => h rfl
    rw [this, prod_empty]
  have hP : cfg.Pfun = deriv cfg.i (toReal cfg.f) := by
    funext x
    simp only [BadConfig.Pfun, param, hlift, hu, mul_one, BadConfig.deriv1]
  rw [BadConfig.hval, hP, rel_deriv_eq_nbr]

/-- The configuration uses the fewest indices in its equations among all optimal pairs with the
same number of equations. -/
def MinEq (cfg : BadConfig k) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → ℤˣ) → ℤˣ) (j : κ), IsOpt cfg g j →
    eqCount (supp (deriv j (toReal g))) = cfg.cval →
    (eqIdx cfg.derivSupp).card ≤ (eqIdx (supp (deriv j (toReal g)))).card

/-- Among the optimal configurations there is one whose equations use the fewest indices. -/
theorem exists_config_minEq (cfg₀ : BadConfig k) (hS : FirstFailure k) : ∃ cfg : BadConfig k, MinEq cfg := by
  classical
  let Q : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (g : (κ → ℤˣ) → ℤˣ) (j : κ), IsOpt cfg₀ g j ∧
      eqCount (supp (deriv j (toReal g))) = cfg₀.cval ∧
      (eqIdx (supp (deriv j (toReal g)))).card = m
  have hQ : ∃ m, Q m := ⟨_, Fin cfg₀.n, inferInstance, inferInstance, cfg₀.f, cfg₀.i,
    isOpt_self cfg₀ hS, rfl, rfl⟩
  obtain ⟨κ, _, _, g, j, hopt, hc, hm⟩ := Nat.find_spec hQ
  have hinfl := hopt.infl_eq
  have hrel := hopt.card_rel_eq
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let cfg : BadConfig k :=
    { n := Fintype.card κ
      f := comap e g
      i := e j
      deg := hopt.1.comap e
      card_rel := (card_relSet_comap e g).trans hopt.2.1
      noncanonical := fun h => hopt.2.2.2.2.2.1 (of_comap e g h)
      irel := mem_relSet.mpr ((isRel_comap e g j).mpr (mem_relSet.mp hopt.2.2.1))
      min_infl := by
        intro κ' _ _ g' j' hg' hj'
        rw [infl_comap, hinfl]
        exact cfg₀.min_infl g' j' hg' hj'
      min_relDeriv := by
        intro κ' _ _ g' j' hg' hj' hle
        rw [infl_comap, hinfl] at hle
        rw [card_rel_deriv_comap, hrel]
        exact cfg₀.min_relDeriv g' j' hg' hj' hle
      max_c := by
        intro κ' _ _ g' j' hg' hj' hle hle'
        rw [infl_comap, hinfl] at hle
        rw [card_rel_deriv_comap, hrel] at hle'
        rw [eqCount_supp_deriv_comap, hc]
        exact cfg₀.max_c g' j' hg' hj' hle hle' }
  have hinfl' : infl cfg.f cfg.i = infl cfg₀.f cfg₀.i := (infl_comap e g j).trans hinfl
  have hrel' : (rel (deriv cfg.i (toReal cfg.f))).card =
      (rel (deriv cfg₀.i (toReal cfg₀.f))).card :=
    (card_rel_deriv_comap e g j).trans hrel
  have hc' : cfg.cval = cfg₀.cval := (eqCount_supp_deriv_comap e g j).trans hc
  refine ⟨cfg, ?_⟩
  intro κ' _ _ g' j' hopt' hc''
  have h1 : (eqIdx cfg.derivSupp).card = Nat.find hQ := by
    rw [← hm]
    show (eqIdx (supp (deriv (e j) (toReal (comap e g))))).card = _
    rw [deriv_toReal_comap]
    exact card_eqIdx_supp_comp_equiv e _
  rw [h1]
  refine Nat.find_min' hQ ⟨κ', inferInstance, inferInstance, g', j', ?_, hc''.trans hc', rfl⟩
  exact ⟨hopt'.1, hopt'.2.1, hopt'.2.2.1, hopt'.2.2.2.1.trans hinfl'.le,
    hopt'.2.2.2.2.1.trans hrel'.le,hopt'.2.2.2.2.2⟩

/-- **The derivatives are copies.** For a configuration whose equations use the fewest indices,
every optimal pair with the same number of equations has at most `h` relevant variables of its
derivative outside the indices of its equations. -/
lemma card_rel_sdiff_eqIdx_le (hmin : MinEq cfg) (hg : IsOpt cfg g j)
    (heq : eqCount (supp (deriv j (toReal g))) = cfg.cval) :
    (rel (deriv j (toReal g)) \ eqIdx (supp (deriv j (toReal g)))).card ≤ cfg.hval := by
  have hne : (supp (deriv j (toReal g))).Nonempty := by
    obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv g j).mp (mem_relSet.mp hg.2.2.1)
    exact ⟨x, mem_supp.mpr hx⟩
  have h1 := card_sdiff_add_card_eq_card (eqIdx_subset_rel hne)
  have h2 := hmin g j hg heq
  have h3 := hg.card_rel_eq
  have h4 : (rel cfg.deriv1).card ≤
      (rel cfg.deriv1 \ eqIdx cfg.Aset).card + (eqIdx cfg.Aset).card := by
    calc (rel cfg.deriv1).card ≤ (rel cfg.deriv1 \ eqIdx cfg.Aset ∪ eqIdx cfg.Aset).card := by
          refine card_le_card fun y hy => ?_
          by_cases hyE : y ∈ eqIdx cfg.Aset
          · exact mem_union_right _ hyE
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hyE⟩)
      _ ≤ _ := card_union_le _ _
  have h4' : (eqIdx cfg.Aset).card = (eqIdx cfg.derivSupp).card := by
    rw [BadConfig.Aset, eqIdx_hull cfg.derivSupp_nonempty]
  have h5 : (rel cfg.deriv1 \ eqIdx cfg.Aset).card ≤ cfg.hval := by
    refine card_le_card (rel_sdiff_eqIdx_subset_rel_param cfg.isFlat_Aset fun x hx => ?_)
    by_contra hne'
    exact hx (cfg.derivSupp_subset_Aset (mem_supp.mpr hne'))
  have h6 : (rel cfg.deriv1).card = (rel (deriv cfg.i (toReal cfg.f))).card := rfl
  omega

end Opt
end MaximalRelevantVariables.Uniqueness.Comparison
open MaximalRelevantVariables.Uniqueness.Comparison
#print axioms dbl_setup
#print axioms weight_bound
#print axioms count_c0
#print axioms exists_config_minEq

namespace MaximalRelevantVariables.Uniqueness.BadConfig

theorem cval_pos {k : ℕ} (cfg : BadConfig k) (hS : FirstFailure k) : 0 < cfg.cval := by
  by_contra! h
  have hc : cfg.cval = 0 := by omega
  have hs : cfg.sval = k := by simpa [hc] using cfg.cval_add_sval
  have hg := cfg.grid hS
  have hh := (cfg.params hS).2.2.2.1
  rw [hs] at hg hh
  apply exclude_zero_common k cfg.rval cfg.hval (cfg.lowerK hS)
    (cfg.three_halves_le_rval hS) hg cfg.influence_bound hh
  have hcount := Comparison.count_c0 hS hc
  rw [← Comparison.hval_eq_of_cval_eq_zero hc] at hcount
  have h1 : (R (k+1) : ℝ) + 2 = 3 * (2:ℝ)^k := by
    exact_mod_cast exact_size (k+1) (by omega)
  have hk := hS.one_le
  have h2 : (R k : ℝ) + 2 = 3 * (2:ℝ)^(k-1) := by exact_mod_cast exact_size k hk
  have hp : (2:ℝ)^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [show (R k : ℝ) = 3 * 2^k / 2 - 2 by linarith,
      show (R (k+1) : ℝ) = 3 * 2^k - 2 by linarith] at hcount
  field_simp at hcount ⊢
  linarith

#print axioms cval_pos
end MaximalRelevantVariables.Uniqueness.BadConfig

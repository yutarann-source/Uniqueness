module
public import MaximalRelevantVariables.Restricted
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- A copy condition stable under the signed embeddings produced by doubling.
structure CopyRule (L : Type) where
  Holds : {κ : Type} → [Fintype κ] → [DecidableEq κ] → ((κ → ℤˣ) → ℝ) → (κ → L) → Prop
  transport : ∀ {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (φ : (κ → ℤˣ) → ℝ) (lab : κ → L) (lab' : κ' → L) (ρ : κ ↪ κ') (s : κ → ℤˣ),
    Holds φ lab → (∀ i ∈ rel φ, lab' (ρ i) = lab i) → Holds (fun w => φ (sEmb ρ s w)) lab'

structure Managed {κ L : Type} [Fintype κ] [DecidableEq κ]
    (R : CopyRule L) (I₀ : ℝ) (r₀ c : ℕ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L) : Prop
    extends Good I₀ r₀ c f J lab where
  copies : ∀ j ∈ J, R.Holds (deriv j (toReal f)) lab

def strictRule {L : Type} (D : (ι → ℤˣ) → ℝ) (base : ι → L) : CopyRule L where
  Holds := fun {κ} _ _ φ lab => ∃ (e : ι ↪ κ) (s : ι → ℤˣ),
    φ = (fun x => D (sEmb e s x)) ∧ ∀ i ∈ rel D, lab (e i) = base i
  transport := by
    rintro κ κ' _ _ _ _ φ lab lab' ρ s ⟨e,σ,he,hb⟩ hlb
    refine ⟨e.trans ρ,fun i => σ i * s (e i),?_,?_⟩
    · rw [he]
      funext w
      apply congrArg D
      funext i
      simp only [sEmb,Function.Embedding.trans_apply,mul_assoc]
    · intro i hi
      have hm : e i ∈ rel φ := by
        rw [he,rel_comp_sEmb]
        exact mem_map.mpr ⟨i,hi,rfl⟩
      exact (hlb _ hm).trans (hb i hi)

abbrev Tracked {κ L : Type} [Fintype κ] [DecidableEq κ]
    (D : (ι → ℤˣ) → ℝ) (base : ι → L) (I₀ : ℝ) (r₀ c : ℕ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L) :=
  Managed (strictRule D base) I₀ r₀ c f J lab

section Track
variable {κ L : Type} [Fintype κ] [DecidableEq κ] {I₀ : ℝ} {r₀ c : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {D : (ι → ℤˣ) → ℝ} {base : ι → L} {R : CopyRule L}

lemma tracked_rep {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (hJ : Managed R I₀ r₀ c f J lab) (hI : 0 < I₀) {g : (κ' → ℤˣ) → ℤˣ} {J' : Finset κ'}
    {lab' : κ' → L}
    (hrep : ∀ l' ∈ J', ∃ l ∈ J, ∃ (ρ : κ ↪ κ') (s : κ → ℤˣ),
      deriv l' (toReal g) = (fun w => deriv l (toReal f) (sEmb ρ s w)) ∧
      (∀ k ∈ rel (deriv l (toReal f)), lab' (ρ k) = lab k) ∧ (∀ k, ρ k ∈ J' → k ∈ J))
    (hle : ∀ w, indF g J' w ≤ 1) : Managed R I₀ r₀ c g J' lab' := by
  refine ⟨good_of_rep hJ.toGood hI hrep hle,?_⟩
  intro j hj
  obtain ⟨l,hl,ρ,s,hd,hlb,_⟩ := hrep j hj
  rw [hd]
  exact R.transport _ lab lab' ρ s (hJ.copies l hl) hlb

lemma tracked_dbl {d : ℕ} (hf : IsMax d f) (hJ : Managed R I₀ r₀ c f J lab) (hI : 0 < I₀)
    {j₀ : κ} (hj₀ : j₀ ∈ J) {a b : κ} (hab : a ≠ b)
    (hlink : Linked (supp (deriv j₀ (toReal f))) a b) (ε : ℤˣ) {V : Finset κ}
    (hV : V = onlyOn f a b ε) :
    ∃ J' : Finset (κ ⊕ V), J' = L7.dblFam J V (onlyOn f a b (-ε)) ∧ V.Nonempty ∧ IsMax d (dbl a b ε V f) ∧
      Managed R I₀ r₀ c (dbl a b ε V f) J' (Sum.elim lab fun v => lab v.1) ∧
      ∀ w, indF (dbl a b ε V f) J' w = dbl a b ε V (indF f J) w := by
  obtain ⟨V', hV'⟩ : ∃ V', V' = onlyOn f a b (-ε) := ⟨_, rfl⟩
  have hne : ∀ l ∈ J, (supp (deriv l (toReal f))).Nonempty := fun l hl => hJ.toGood.supp_nonempty hI hl
  have haJ : a ∉ J := fun h =>
    hJ.notMem_rel a h j₀ hj₀ (mem_rel_of_linked hab hlink (hne j₀ hj₀))
  have hbJ : b ∉ J := fun h =>
    hJ.notMem_rel b h j₀ hj₀ (mem_rel_of_linked hab.symm hlink.symm (hne j₀ hj₀))
  have hla : ∀ l ∈ J, l ≠ a := fun l hl h => haJ (h ▸ hl)
  have hlb : ∀ l ∈ J, l ≠ b := fun l hl h => hbJ (h ▸ hl)
  have hlabab : lab a = lab b := hJ.lab_of_linked j₀ hj₀ a b hab hlink
  have haV : a ∉ V := by
    rw [hV]
    exact notMem_onlyOn_left f a b ε
  have hbV : b ∉ V := by
    rw [hV]
    exact notMem_onlyOn_right f a b ε
  have hVV' : ∀ l ∈ V, l ∉ V' := by
    intro l hlV hlV'
    rw [hV] at hlV
    rw [hV'] at hlV'
    exact Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hlV (onlyOn_subset f a b (-ε) hlV')
  have hsideV : ∀ l ∈ V, ∀ x ∈ supp (deriv l (toReal f)), x a * x b = ε := by
    intro l hl x hx
    rw [hV] at hl
    exact side_of_mem_onlyOn hab hl hx
  have hsideV' : ∀ l ∈ V', ∀ x ∈ supp (deriv l (toReal f)), x a * x b = -ε := by
    intro l hl x hx
    rw [hV'] at hl
    exact side_of_mem_onlyOn hab hl hx
  have hVne : V.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne j₀ hj₀
    have hmem : j₀ ∈ onlyOn f a b (x₀ a * x₀ b) :=
      mem_onlyOn_of_side hab _ (hla j₀ hj₀) (hlb j₀ hj₀) (hne j₀ hj₀)
        fun x hx => hlink x hx x₀ hx₀
    have hc := card_onlyOn_eq f hf hab
    have hpos : 0 < (onlyOn f a b (x₀ a * x₀ b)).card := Finset.card_pos.mpr ⟨j₀, hmem⟩
    rw [← Finset.card_pos, hV]
    rcases Int.units_eq_one_or ε with h | h <;>
      rcases Int.units_eq_one_or (x₀ a * x₀ b) with h' | h' <;>
      rw [h] <;> rw [h'] at hpos <;> omega
  -- an index of `J` on neither side does not see both `a` and `b`, nor the indices of `V`
  have hother : ∀ l ∈ J, l ∉ V → l ∉ V' →
      a ∉ rel (deriv l (toReal f)) ∨ b ∉ rel (deriv l (toReal f)) := by
    intro l hl hlV hlV'
    by_contra hcon
    push Not at hcon
    have hlk := hJ.linked_of_lab l hl a hcon.1 b hcon.2 hlabab
    obtain ⟨x₀, hx₀⟩ := hne l hl
    have hmem := mem_onlyOn_of_side hab (x₀ a * x₀ b) (hla l hl) (hlb l hl) (hne l hl)
      fun x hx => hlk x hx x₀ hx₀
    rcases eq_or_ne (x₀ a * x₀ b) ε with h | h
    · rw [h, ← hV] at hmem
      exact hlV hmem
    · rw [Int.units_ne_iff_eq_neg.mp h, ← hV'] at hmem
      exact hlV' hmem
  have hotherV : ∀ l ∈ J, l ∉ V → l ∉ V' → ∀ k ∈ rel (deriv l (toReal f)), k ∉ V := by
    intro l hl hlV hlV' k hk hkV
    have hkl : k ≠ l := fun h => notMem_rel_deriv l _ (h ▸ hk)
    have hka : k ≠ a := fun h => haV (h ▸ hkV)
    have hkb : k ≠ b := fun h => hbV (h ▸ hkV)
    have h := mem_relSet_onSide_of_rel hab (hla l hl) (hlb l hl) hka hkb hkl hk
      (hother l hl hlV hlV') (-ε)
    rw [hV] at hkV
    exact Finset.disjoint_left.mp (disjoint_onlyOn f a b ε) hkV h
  have hR1 : ∀ l ∈ V, deriv (Sum.inl l) (toReal (dbl a b ε V f)) =
      fun w => deriv l (toReal f) (sEmb Function.Embedding.inl 1 w) := by
    intro l hlV
    funext w
    rw [toReal_dbl, deriv_dbl_inl_mem (toReal f) ε haV hbV hlV w, sEmb_inl_one]
    split_ifs with h
    · rfl
    · by_contra hne'
      exact h (hsideV l hlV _ (mem_supp.mpr (Ne.symm hne')))
  have hR4 : ∀ v : V, deriv (Sum.inr v) (toReal (dbl a b ε V f)) =
      fun w => deriv (v : κ) (toReal f) (sEmb (dblIdx V) (Function.update 1 a (-1)) w) := by
    intro v
    funext w
    rw [toReal_dbl, deriv_dbl_inr (toReal f) ε haV hbV v w, sEmb_dblIdx haV]
    split_ifs with h
    · by_contra hne'
      have h' := hsideV v.1 v.2 _ (mem_supp.mpr (Ne.symm hne'))
      rw [otherPt_mul_otherPt hab haV hbV, h] at h'
      exact neg_units_ne_self ε h'
    · rfl
  have hR23 : ∀ l ∈ J, l ∉ V → ∀ (ρ : κ ↪ κ ⊕ V) (s : κ → ℤˣ),
      (∀ w, ∀ k ∈ rel (deriv l (toReal f)), sEmb ρ s w k = dblPt a b ε V w k) →
      deriv (Sum.inl l) (toReal (dbl a b ε V f)) = fun w => deriv l (toReal f) (sEmb ρ s w) := by
    intro l hl hlV ρ s hag
    funext w
    rw [toReal_dbl, deriv_dbl_inl (toReal f) ε V (hla l hl) (hlb l hl) hlV, dbl_eq_dblPt]
    exact dependsOn_rel _ _ _ fun k hk => (hag w k hk).symm
  have hA2 : ∀ l ∈ J, l ∉ V → l ∉ V' → a ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)), sEmb Function.Embedding.inl 1 w k = dblPt a b ε V w k := by
    intro l hl hlV hlV' ha w k hk
    have hkV : k ∉ V := hotherV l hl hlV hlV' k hk
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [sEmb_inl_one]
    by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
    · rw [dblPt_of_eq h]
    · rw [dblPt_of_ne h, otherPt_of_notMem w hkV hka]
  have hA3 : ∀ l ∈ J, l ∉ V → l ∉ V' → b ∉ rel (deriv l (toReal f)) → ∀ w : κ ⊕ V → ℤˣ,
      ∀ k ∈ rel (deriv l (toReal f)),
        sEmb (swapInl a b V) (Function.update 1 a ε) w k = dblPt a b ε V w k := by
    intro l hl hlV hlV' hb w k hk
    have hkV : k ∉ V := hotherV l hl hlV hlV' k hk
    have hkb : k ≠ b := fun h => hb (h ▸ hk)
    simp only [sEmb, swapInl_apply]
    by_cases hka : k = a
    · rw [hka, Equiv.swap_apply_left, Function.update_self]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dblPt_of_eq h]
        exact (units_mul_eq_iff_eq_mul.mp h).symm
      · rw [dblPt_of_ne h, otherPt_self haV, units_mul_ne_iff_eq_neg_mul.mp h, neg_mul, neg_neg]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Function.update_of_ne hka, Pi.one_apply, one_mul]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · rw [dblPt_of_eq h]
      · rw [dblPt_of_ne h, otherPt_of_notMem w hkV hka]
  obtain ⟨J', hJ'⟩ : ∃ J' : Finset (κ ⊕ V),
      J' = (J.filter (· ∉ V')).disjSum (J.subtype (· ∈ V)) := ⟨_, rfl⟩
  have hinl : ∀ k, (Sum.inl k : κ ⊕ V) ∈ J' → k ∈ J := fun k hk => by
    rw [hJ', Finset.inl_mem_disjSum, Finset.mem_filter] at hk
    exact hk.1
  have hF : ∀ w, indF (dbl a b ε V f) J' w = dbl a b ε V (indF f J) w := by
    intro w
    rw [dbl_eq_dblPt]
    unfold indF
    rw [hJ', Finset.sum_disjSum]
    have h2 : ∑ v ∈ J.subtype (· ∈ V),
        (if w ∈ hull (supp (deriv (Sum.inr v) (toReal (dbl a b ε V f)))) then (1 : ℝ) else 0) =
        ∑ l ∈ J.filter (· ∈ V),
          if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then 1 else 0 := by
      rw [← Finset.sum_subtype_eq_sum_filter
        (fun l => if otherPt a V w ∈ hull (supp (deriv l (toReal f))) then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun v _ => if_congr ?_ rfl rfl
      rw [mem_hull_supp_of_eq (hR4 v) w, sEmb_dblIdx haV]
    rw [h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    by_cases hlV : l ∈ V
    · have hlV' := hVV' l hlV
      have hA := hull_side (hne l hl) (hsideV l hlV)
      have e1 : w ∈ hull (supp (deriv (Sum.inl l) (toReal (dbl a b ε V f)))) ↔
          (fun k => w (Sum.inl k)) ∈ hull (supp (deriv l (toReal f))) := by
        rw [mem_hull_supp_of_eq (hR1 l hlV) w, sEmb_inl_one]
      rw [ite_eq_left hlV', ite_eq_left hlV]
      by_cases h : w (Sum.inl a) * w (Sum.inl b) = ε
      · have hout : otherPt a V w ∉ hull (supp (deriv l (toReal f))) := fun hmem => by
          have h' := hA _ hmem
          rw [otherPt_mul_otherPt hab haV hbV, h] at h'
          exact neg_units_ne_self ε h'
        rw [ite_eq_right hout, add_zero, dblPt_of_eq h]
        exact if_congr e1 rfl rfl
      · have hout : (fun k => w (Sum.inl k)) ∉ hull (supp (deriv l (toReal f))) :=
          fun hmem => h (hA _ hmem)
        rw [ite_eq_right (mt e1.mp hout), zero_add, dblPt_of_ne h]
    · rw [ite_eq_right hlV, add_zero]
      by_cases hlV' : l ∈ V'
      · have hout : dblPt a b ε V w ∉ hull (supp (deriv l (toReal f))) := fun hmem => by
          have h' := hull_side (hne l hl) (hsideV' l hlV') _ hmem
          rw [dblPt_side hab ε haV hbV] at h'
          exact neg_units_ne_self ε h'.symm
        rw [ite_eq_right (not_not.mpr hlV'), ite_eq_right hout]
      · rw [ite_eq_left hlV']
        rcases hother l hl hlV hlV' with ha | hb
        · exact if_congr ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha)) w).trans
            (mem_hull_congr (hne l hl) (hA2 l hl hlV hlV' ha w))) rfl rfl
        · exact if_congr ((mem_hull_supp_of_eq (hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb)) w).trans
            (mem_hull_congr (hne l hl) (hA3 l hl hlV hlV' hb w))) rfl rfl
  refine ⟨J', by rw [hJ', hV']; rfl, hVne, by subst hV; exact isMax_dbl f hf hab ε hVne, tracked_rep hJ hI ?_ ?_, hF⟩
  · intro l' hl'
    rcases l' with l | v
    · have hl'' := hl'
      rw [hJ', Finset.inl_mem_disjSum, Finset.mem_filter] at hl''
      obtain ⟨hl, hlV'⟩ := hl''
      by_cases hlV : l ∈ V
      · exact ⟨l, hl, Function.Embedding.inl, 1, hR1 l hlV, fun k _ => rfl, hinl⟩
      · rcases hother l hl hlV hlV' with ha | hb
        · exact ⟨l, hl, Function.Embedding.inl, 1, hR23 l hl hlV _ _ (hA2 l hl hlV hlV' ha),
            fun k _ => rfl, hinl⟩
        · refine ⟨l, hl, swapInl a b V, Function.update 1 a ε,
            hR23 l hl hlV _ _ (hA3 l hl hlV hlV' hb), fun k hk => ?_, fun k hk => ?_⟩
          · have hkb : k ≠ b := fun h => hb (h ▸ hk)
            rw [swapInl_apply, Sum.elim_inl]
            by_cases hka : k = a
            · rw [hka, Equiv.swap_apply_left, hlabab]
            · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
          · rw [swapInl_apply] at hk
            have hk' := hinl _ hk
            have h1 : Equiv.swap a b k ≠ a := fun h => haJ (h ▸ hk')
            have h2 : Equiv.swap a b k ≠ b := fun h => hbJ (h ▸ hk')
            have hka : k ≠ a := fun h => h2 (by rw [h, Equiv.swap_apply_left])
            have hkb : k ≠ b := fun h => h1 (by rw [h, Equiv.swap_apply_right])
            rwa [Equiv.swap_apply_of_ne_of_ne hka hkb] at hk'
    · have hl'' := hl'
      rw [hJ', Finset.inr_mem_disjSum, Finset.mem_subtype] at hl''
      refine ⟨v.1, hl'', dblIdx V, Function.update 1 a (-1), hR4 v, fun k _ => ?_, fun k hk => ?_⟩
      · rw [dblIdx_apply]
        split_ifs <;> rfl
      · rw [dblIdx_apply] at hk
        split_ifs at hk with hkV
        · rw [hJ', Finset.inr_mem_disjSum, Finset.mem_subtype] at hk
          exact hk
        · exact hinl k hk
  · intro w
    rw [hF w, dbl_eq_dblPt]
    exact hJ.le_one _

lemma tracked_descent {d M : ℕ} (C : ComparisonClass d) (hf : C.mem f) (hJ : Tracked D base I₀ r₀ c f J lab) (hI : 0 < I₀)
    (hJM : J.card = M)
    (hmax : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (g : (κ' → ℤˣ) → ℤˣ) (J' : Finset κ'),
      C.mem g → ∀ lab' : κ' → L, Tracked D base I₀ r₀ c g J' lab' → J'.card ≤ M)
    {S : Finset κ} (hSne : S.Nonempty) (hS : fourier (indF f J) S ≠ 0) :
    ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (g : (κ' → ℤˣ) → ℤˣ) (J' : Finset κ')
      (lab' : κ' → L), C.mem g ∧ Tracked D base I₀ r₀ c g J' lab' ∧ J'.card = M ∧
      ∃ T : Finset κ', T.Nonempty ∧ T.card < S.card ∧ fourier (indF g J') T ≠ 0 := by
  have hsum : ∑ j ∈ J, ∑ x ∈ hull (supp (deriv j (toReal f))), chi S x ≠ 0 := by
    rw [← sum_indF_mul]
    intro h0
    apply hS
    rw [fourier, h0, mul_zero]
  obtain ⟨j, hj, hjS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨a, ha, b, hb, hab, hlink⟩ := exists_linked_of_sum_chi hSne hjS
  have haV := notMem_onlyOn_left f a b
  have hbV := notMem_onlyOn_right f a b
  have hsize : ∀ (ε : ℤˣ) (J' : Finset (κ ⊕ onlyOn f a b ε)) (lab' : κ ⊕ onlyOn f a b ε → L),
      Tracked D base I₀ r₀ c (dbl a b ε (onlyOn f a b ε) f) J' lab' →
      (∀ w, indF (dbl a b ε (onlyOn f a b ε) f) J' w =
        dbl a b ε (onlyOn f a b ε) (indF f J) w) →
      (fourier (indF f J) ∅ + sgn ε * fourier (indF f J) {a, b}) * 2 ^ c = J'.card := by
    intro ε J' lab' hJ' hF
    have hFe : indF (dbl a b ε (onlyOn f a b ε) f) J' = dbl a b ε (onlyOn f a b ε) (indF f J) :=
      funext hF
    have h := fourier_dbl_of_disjoint (indF f J) hab ε (haV ε) (hbV ε) (T := ∅)
      (Finset.notMem_empty a) (Finset.notMem_empty b) (Finset.disjoint_empty_left _)
    rw [Finset.map_empty, ← hFe, Finset.insert_empty] at h
    rw [← h]
    exact hJ'.toGood.fourier_empty hI
  obtain ⟨J₁, -, hne₁, -, hJ₁, hF₁⟩ := tracked_dbl (C.maximal hf) hJ hI hj hab hlink 1 rfl
  obtain ⟨J₂, -, hne₂, -, hJ₂, hF₂⟩ := tracked_dbl (C.maximal hf) hJ hI hj hab hlink (-1) rfl
  have hg₁ := C.closed hf hab 1 hne₁
  have hg₂ := C.closed hf hab (-1) hne₂
  have h₀ := hJ.toGood.fourier_empty hI
  rw [hJM] at h₀
  have h₁ := hsize 1 J₁ _ hJ₁ hF₁
  have h₂ := hsize (-1) J₂ _ hJ₂ hF₂
  have hle₁ : (J₁.card : ℝ) ≤ M := by exact_mod_cast hmax _ _ J₁ hg₁ _ hJ₁
  have hle₂ : (J₂.card : ℝ) ≤ M := by exact_mod_cast hmax _ _ J₂ hg₂ _ hJ₂
  have hpow : (0 : ℝ) < 2 ^ c := by positivity
  rw [sgn_one, one_mul, add_mul] at h₁
  rw [sgn_neg, sgn_one, neg_one_mul, add_mul, neg_mul] at h₂
  have hab0 : fourier (indF f J) {a, b} = 0 := by
    have e : fourier (indF f J) {a, b} * 2 ^ c = 0 := le_antisymm (by linarith) (by linarith)
    exact (mul_eq_zero.mp e).resolve_right hpow.ne'
  have hJ₁M : J₁.card = M := by
    rw [hab0, zero_mul, add_zero, h₀] at h₁
    exact_mod_cast h₁.symm
  have hab' : ({a, b} : Finset κ) ≠ S := fun h => hS (h ▸ hab0)
  have hbS : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (S.erase a).erase b := ⟨_, rfl⟩
  have haT : a ∉ T := fun h =>
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hT ▸ h)) rfl
  have hbT : b ∉ T := fun h => Finset.ne_of_mem_erase (hT ▸ h) rfl
  have hins : insert a (insert b T) = S := by
    rw [hT, Finset.insert_erase hbS, Finset.insert_erase ha]
  have hTlt : T.card < S.card := by
    rw [hT]
    exact (Finset.card_erase_lt_of_mem hbS).trans (Finset.card_erase_lt_of_mem ha)
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hT0
    apply hab'
    rw [← hins, hT0, Finset.insert_empty]
  by_cases hT0 : fourier (indF f J) T = 0
  · refine ⟨κ ⊕ onlyOn f a b 1, inferInstance, inferInstance, _, J₁, _, hg₁, hJ₁, hJ₁M,
      T.map Function.Embedding.inl, hTne.map, by rw [Finset.card_map]; exact hTlt, ?_⟩
    have hFe : indF (dbl a b 1 (onlyOn f a b 1) f) J₁ = dbl a b 1 (onlyOn f a b 1) (indF f J) :=
      funext hF₁
    rw [hFe]
    by_cases hTV : Disjoint T (onlyOn f a b 1)
    · rw [fourier_dbl_of_disjoint (indF f J) hab 1 (haV 1) (hbV 1) haT hbT hTV, hins, hT0,
        sgn_one, zero_add, one_mul]
      exact hS
    · rw [fourier_dbl_of_not_disjoint (indF f J) hab 1 (haV 1) (hbV 1) haT hbT hTV, hins, hT0,
        sgn_one, zero_add, one_mul]
      exact div_ne_zero hS two_ne_zero
  · exact ⟨κ, inferInstance, inferInstance, f, J, lab, hf, hJ, hJM, T, hTne, hTlt, hT0⟩

end Track

theorem tracked_partition {d : ℕ} (C : ComparisonClass d) {f₀ : (ι → ℤˣ) → ℤˣ}
    (hbase : C.mem f₀) {i₀ : ι} (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
      (P : Partition f (eqCount (supp (deriv i₀ (toReal f₀))))
        (2 ^ eqCount (supp (deriv i₀ (toReal f₀))))),
      C.mem f ∧
      (∀ j, infl f (P.idx j) = infl f₀ i₀) ∧
      (∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv i₀ (toReal f₀))).card) ∧
      ∃ (J : Finset κ) (lab : κ → Finset ι),
        Tracked (deriv i₀ (toReal f₀)) (blockOf (supp (deriv i₀ (toReal f₀)))) (infl f₀ i₀) (rel (deriv i₀ (toReal f₀))).card
          (eqCount (supp (deriv i₀ (toReal f₀)))) f J lab ∧
        ∀ j, P.idx j ∈ J := by
  classical
  set c := eqCount (supp (deriv i₀ (toReal f₀))) with hc
  set I₀ := infl f₀ i₀ with hI₀
  set r₀ := (rel (deriv i₀ (toReal f₀))).card with hr₀
  have hI : 0 < I₀ := (infl_pos_iff f₀ i₀).mpr hi₀
  -- `P m`: some maximizer carries a good family of `m` flats
  let P : ℕ → Prop := fun m => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset ι),
    C.mem f ∧ Tracked (deriv i₀ (toReal f₀)) (blockOf (supp (deriv i₀ (toReal f₀)))) I₀ r₀ c f J lab ∧ J.card = m
  have hP1 : P 1 := by
    refine ⟨ι,_,_,f₀,{i₀},blockOf (supp (deriv i₀ (toReal f₀))),hbase,
      ⟨good_base f₀ i₀,?_⟩,card_singleton _⟩
    intro j hj
    rw [mem_singleton.mp hj]
    refine ⟨Function.Embedding.refl ι,fun _ => 1,?_,fun _ _ => rfl⟩
    funext w
    apply congrArg (deriv i₀ (toReal f₀))
    funext i
    simp [sEmb]
  have hPle : ∀ m, P m → m ≤ 2 ^ c := by
    rintro m ⟨κ, _, _, f, J, lab, -, hJ, rfl⟩
    exact hJ.toGood.card_le hI
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.findGreatest P (2 ^ c) := ⟨_, rfl⟩
  have hMmax : ∀ m, P m → m ≤ M := fun m hm => by
    rw [hM]
    exact Nat.le_findGreatest (hPle m hm) hm
  have hPM : P M := by
    rw [hM]
    exact Nat.findGreatest_spec (hPle 1 hP1) hP1
  have hmax : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (g : (κ' → ℤˣ) → ℤˣ)
      (J' : Finset κ'), C.mem g → ∀ lab' : κ' → Finset ι,
      Tracked (deriv i₀ (toReal f₀)) (blockOf (supp (deriv i₀ (toReal f₀)))) I₀ r₀ c g J' lab' → J'.card ≤ M :=
    fun κ' _ _ g J' hg lab' hJ' =>
      hMmax _ ⟨κ', inferInstance, inferInstance, g, J', lab', hg, hJ', rfl⟩
  have hQ : ∀ s : ℕ, ¬ ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → Finset ι),
      C.mem f ∧ Tracked (deriv i₀ (toReal f₀)) (blockOf (supp (deriv i₀ (toReal f₀)))) I₀ r₀ c f J lab ∧ J.card = M ∧
      ∃ S : Finset κ, S.Nonempty ∧ S.card = s ∧ fourier (indF f J) S ≠ 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      rintro ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hSne, rfl, hS⟩
      obtain ⟨κ', _, _, g, J', lab', hg, hJ', hJ'M, T, hTne, hTlt, hT⟩ :=
        tracked_descent C hf hJ hI hJM hmax hSne hS
      exact ih T.card hTlt ⟨κ', _, _, g, J', lab', hg, hJ', hJ'M, T, hTne, rfl, hT⟩
  obtain ⟨κ, _, _, f, J, lab, hf, hJ, hJM⟩ := hPM
  have hJne : J.Nonempty := by
    rw [← Finset.card_pos, hJM]
    exact lt_of_lt_of_le Nat.one_pos (hMmax 1 hP1)
  have hcov : ∀ x, indF f J x = 1 := by
    refine hJ.toGood.one_of_fourier hI hJne fun S hS => ?_
    by_contra hS0
    exact hQ S.card ⟨κ, _, _, f, J, lab, hf, hJ, hJM, S, hS, rfl, hS0⟩
  have hJcard : J.card = 2 ^ c := by
    have h1 := hJ.toGood.fourier_empty hI
    have h2 : fourier (indF f J) ∅ = 1 := by
      rw [fourier]
      simp only [chi_empty, mul_one, hcov, Finset.sum_const, Finset.card_univ, card_cube,
        nsmul_eq_mul]
      push_cast
      field_simp
    rw [h2, one_mul] at h1
    exact_mod_cast h1.symm
  let eJ : J ≃ Fin (2 ^ c) := Finset.equivFinOfCardEq hJcard
  have hmemJ : ∀ j, (eJ.symm j).1 ∈ J := fun j => (eJ.symm j).2
  have hneJ : ∀ j, (supp (deriv (eJ.symm j).1 (toReal f))).Nonempty := fun j =>
    hJ.toGood.supp_nonempty hI (hmemJ j)
  refine ⟨κ, inferInstance, inferInstance, f,
    { idx := fun j => (eJ.symm j).1
      A := fun j => hull (supp (deriv (eJ.symm j).1 (toReal f)))
      flat := fun j => isFlat_hull (hneJ j)
      eq_hull := fun j => rfl
      idx_rel := fun j =>
        (infl_pos_iff f _).mp (lt_of_lt_of_eq hI (hJ.infl_eq _ (hmemJ j)).symm)
      idx_notMem_eqIdx := fun j => by
        rw [eqIdx_hull (hneJ j), mem_eqIdx]
        rintro ⟨β, hβ, hl⟩
        exact notMem_rel_deriv _ _ (mem_rel_of_linked (Ne.symm hβ) hl (hneJ j))
      pairwiseDisjoint := fun j l hjl => by
        rw [Finset.disjoint_left]
        intro x hxj hxl
        have hne : (eJ.symm j).1 ≠ (eJ.symm l).1 := fun h =>
          hjl (eJ.symm.injective (Subtype.ext h))
        have h2 : (2 : ℝ) ≤ indF f J x := by
          unfold indF
          calc (2 : ℝ) = ∑ k ∈ {(eJ.symm j).1, (eJ.symm l).1},
                if x ∈ hull (supp (deriv k (toReal f))) then (1 : ℝ) else 0 := by
                rw [Finset.sum_pair hne, ite_eq_left hxj, ite_eq_left hxl]
                norm_num
            _ ≤ _ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by
                  split_ifs <;> norm_num
                intro k hk
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact hmemJ j
                · rw [Finset.mem_singleton.mp hk]
                  exact hmemJ l
        linarith [hJ.le_one x]
      cover := fun x => by
        have h : (∑ k ∈ J, if x ∈ hull (supp (deriv k (toReal f))) then (1 : ℝ) else 0) ≠ 0 := by
          have h' := hcov x
          unfold indF at h'
          rw [h']
          exact one_ne_zero
        obtain ⟨k, hk, hxk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        refine ⟨eJ ⟨k, hk⟩, ?_⟩
        show x ∈ hull (supp (deriv (eJ.symm (eJ ⟨k, hk⟩)).1 (toReal f)))
        rw [Equiv.symm_apply_apply]
        by_contra hx
        exact hxk (ite_eq_right hx)
      eqCount_eq := fun j => by
        rw [eqCount_hull (hneJ j)]
        exact hJ.eqCount_eq _ (hmemJ j) },
    hf, fun j => hJ.infl_eq _ (hmemJ j), (fun j => hJ.card_rel _ (hmemJ j)),
    J, lab, hJ, hmemJ⟩


end MaximalRelevantVariables.Uniqueness


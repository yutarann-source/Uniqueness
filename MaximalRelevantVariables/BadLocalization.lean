module
public import MaximalRelevantVariables.CommonPair
public import MaximalRelevantVariables.MaskRoot
public import MaximalRelevantVariables.MinimumFlat
public import MaximalRelevantVariables.LocalizationBase
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {f : (ι → ℤˣ) → ℤˣ}

lemma canonical_of_partition (hf : IsMax (k+2) f)
    (P : Partition f (k+1) (2^(k+1))) (ih : UniqueAt (k+1)) :
    CanonicalOn f (k+2) := by
  obtain ⟨le,ge⟩ := tight_partition hf.1 P le_rfl
  rw [hf.2,R_eq_maxRelevant,theorem_1.2 _ (by omega),show k+2-1 = k+1 by omega] at ge
  have ht : P.Z.card = 2 * (2^(k+1)-1) := by
    have hp : 0 < (2:ℕ)^(k+1) := by positivity
    omega
  obtain ⟨a,b,hab,hl⟩ := common_pair P ht (k := k) rfl
  exact max_switch hf hab (mask_degree hf.1 P le_rfl hl) ih

theorem canonical_of_full_count (ih : ∀ j, 1 ≤ j → j < k+2 → UniqueAt j)
    (hf : IsMax (k+2) f) {i : ι} (hi : i ∈ relSet f)
    (hc : k+1 ≤ eqCount (supp (deriv i (toReal f)))) : CanonicalOn f (k+2) := by
  by_contra hn
  obtain ⟨κ,ft,de,g,P,hg,_⟩ := partition_of_inverse (inverse_of_induction ih)
    (show Bad (k+2) f from ⟨hf,hn⟩) hi
  have he := le_antisymm (eqCount_supp_deriv_le f hf.1 hi) hc
  rw [he] at P
  exact hg.2 (canonical_of_partition hg.1 P (ih (k+1) (by omega) (by omega)))

/-- Equation (30), clearing the denominator. -/
theorem bad_influence (ih : ∀ j, 1 ≤ j → j < k+2 → UniqueAt j)
    (hf : Bad (k+2) f) {i : ι} (hi : i ∈ relSet f) :
    3 ≤ 2 * (2:ℝ)^(k+1) * infl f i := by
  by_contra! h
  exact hf.2 (canonical_of_full_count ih hf.1 hi (minimum_flat hf.1 hi h).2.ge)


theorem bad_degree_bound (ih : ∀ j, 1 ≤ j → j < k+2 → UniqueAt j)
    (hf : Bad (k+2) f) : 5 ≤ k+2 := by
  have h := sum_le_sum (s := relSet f) (fun i hi => bad_influence ih hf hi)
  rw [sum_const,nsmul_eq_mul,← mul_sum,hf.1.2,R_eq_maxRelevant,theorem_1.2 _ (by omega)] at h
  have le : ∑ i ∈ relSet f, infl f i ≤ ∑ i, infl f i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by unfold infl;positivity
  have total : ∑ i, infl f i ≤ ((k+2 : ℕ) : ℝ) := by
    simp_rw [infl_eq_sum_fourier,sum_filter]
    exact total_influence_le f hf.1.1
  have bound := h.trans (mul_le_mul_of_nonneg_left (le.trans total) (by positivity))
  by_contra hn
  have hk : k ≤ 2 := by omega
  interval_cases k <;> norm_num at bound

theorem unique_through_four (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 4) : UniqueAt d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => omega
    | 1 => exact @unique_one
    | k+2 =>
      intro n f hdeg hcard
      by_contra hn
      have hb : Bad (k+2) f := by
        refine ⟨⟨(degree_le_iff _ _).mp hdeg,?_⟩,hn⟩
        rw [← relevantSet_eq_relSet,R_eq_maxRelevant,theorem_1.2 _ (by omega)]
        exact hcard
      have := bad_degree_bound (fun j hj he => ih j he hj (by omega)) hb
      omega
open _root_.MaximalRelevantVariables.Uniqueness.Localization
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {g : (κ → ℤˣ) → ℤˣ} {d : ℕ}

omit [Fintype κ] [DecidableEq κ] in
lemma canonical_of_max_substitution (hg : CanonicalOn g d) (hf : IsMax d f)
    (hd : 1 ≤ d) (p : κ → ι) (s : κ → ℤˣ)
    (he : ∀ x, f x = g (fun j => s j * x (p j))) : CanonicalOn f d := by
  obtain ⟨e,σ,eq⟩ := hg
  let l := p ∘ e
  have ht (x) : f x = (tree (d-1)).eval (fun j => (σ j * s (e j)) * x (l j)) := by
    rw [he,eq]
    simp only [l,Function.comp_apply,mul_assoc]
  have sub : relSet f ⊆ univ.image l := by
    intro i hi
    by_contra hn
    obtain ⟨x,hx⟩ := mem_relSet.mp hi
    apply hx
    rw [ht,ht x]
    congr 1
    funext j
    rw [Function.update_of_ne (show l j ≠ i from fun h => hn (mem_image.mpr ⟨j,mem_univ _,h⟩))]
  have hh := card_le_card sub
  rw [hf.2,R_eq_maxRelevant,theorem_1.2 d hd] at hh
  have inj : Function.Injective l := by
    have hc : (univ.image l).card = (univ : Finset (tree (d-1)).Index).card := by
      refine le_antisymm card_image_le ?_
      rw [card_univ]
      have h := tree_size (d-1)
      omega
    exact fun i j h => injOn_of_card_image_eq hc (mem_univ i) (mem_univ j) h
  exact ⟨⟨l,inj⟩,fun j => σ j * s (e j),ht⟩

lemma generic_unique (ih : UniqueAt d) (hf : IsMax d f) (hd : 1 ≤ d) : CanonicalOn f d := by
  let e := Fintype.equivFin ι
  apply of_comap e
  apply ih
  · exact (degree_le_iff _ _).mpr (hf.1.comap e)
  · rw [relevantSet_eq_relSet,card_relSet_comap,hf.2,R_eq_maxRelevant,theorem_1.2 d hd]

/-- Localizing to a proper flat without increasing degree forces canonicity.
The support count up to hNN follows the numerical Lemma 5. -/
theorem flat_forces_canonical (ih : ∀ j, 1 ≤ j → j < k+2 → UniqueAt j)
    (hmax : IsMax (k+2) f) {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (ht0 : 0 < eqCount F) (htk : eqCount F ≤ k+1)
    (hdeg : DegLE (fun x => if x ∈ F then toReal f x else 0) (k+2)) :
    CanonicalOn f (k+2) := by
  obtain ⟨hf,hN⟩ := hmax
  let l := k+1 - eqCount F
  have he : k+2 - eqCount F = l+1 := by unfold l;omega
  have ht : eqCount F + l = k+1 := by unfold l;omega
  let G := (tree l).eval
  have hG : DegLE (toReal G) (l+1) := tree_degree_bound l
  obtain ⟨i,hi,hGc⟩ := tree_leaf l
  change i ∈ relSet G at hi
  change l ≤ eqCount (supp (deriv i (toReal G))) at hGc
  have hGcard : (relSet G).card = R (k+2 - eqCount F) := by
    rw [he,R_eq_maxRelevant,theorem_1.2 _ (by omega),Nat.add_sub_cancel]
    exact tree_count l
  have hdeg' : DegLE (restr f F) (k + 2) := hdeg
  have hφ0 : ∀ x, x ∉ F → restr f F x = 0 := fun x hx => ite_eq_right hx
  have hu : DegLE (param F (restr f F)) (k + 2 - eqCount F) :=
    (degLE_iff_param hF hφ0 _).mp (hdeg'.mono (by omega))
  have hgu : ∀ x, toReal (fun z => f (lift F z) * flatSign F (lift F z)) x =
      param F (restr f F) x := fun x => by
    simp only [toReal, param, restr, ite_eq_left (lift_mem hF x), sgn_mul,
      sgn_flatSign (lift_mem hF x)]
  have hcardu : (rel (param F (restr f F))).card ≤ R (k + 2 - eqCount F) := by
    have h1 := card_relSet_le_R _ (hu.congr fun x => (hgu x).symm)
    rwa [← rel_toReal, funext hgu] at h1
  obtain ⟨y, hy⟩ := mem_relSet.mp hi
  have hdegN : DegLE (toReal (newFun f F G)) (k + 2) :=
    degLE_newFun hF hf hdeg' hG (by omega)
  have hsub : ((relSet f) \ rel (param F (restr f F))).disjSum (relSet G) ⊆
      relSet (newFun f F G) := by
    intro v hv
    rcases v with j | b
    · rw [inl_mem_disjSum, mem_sdiff] at hv
      by_cases hjF : j ∈ eqIdx F
      · exact rel_newFun_of_mem_eqIdx hF hy hjF
      · exact rel_newFun_of_notMem hF G hjF hv.1 hv.2
    · rw [inr_mem_disjSum] at hv
      exact rel_newFun_inr hF hv
  have hNN : (relSet (newFun f F G)).card = R (k + 2) := by
    refine le_antisymm (card_relSet_le_R _ hdegN) ?_
    have h1 := card_le_card hsub
    rw [card_disjSum] at h1
    have h2 := le_card_sdiff (rel (param F (restr f F))) (relSet f)
    omega
  have hi₀ : Sum.inr i ∈ relSet (newFun f F G) := rel_newFun_inr hF hi
  have hc : k+1 ≤ eqCount (supp (deriv (Sum.inr i) (toReal (newFun f F G)))) := by
    have hne : (supp (deriv (Sum.inr i) (toReal (newFun f F G)))).Nonempty := by
      obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv _ _).mp (mem_relSet.mp hi₀)
      exact ⟨w, mem_supp.mpr hw⟩
    have hneG : (supp (deriv i (toReal G))).Nonempty := by
      obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv G i).mp (mem_relSet.mp hi)
      exact ⟨w, mem_supp.mpr hw⟩
    have h1 := eqCount_le_of_subset hne (supp_deriv_newFun_subset f F G i)
    have h2 := eqCount_prodSet hF.1 hneG
    omega

  have hg := canonical_of_full_count ih (show IsMax (k+2) (newFun f F G) from ⟨hdegN,hNN⟩) hi₀ hc
  let B := fun z => f (lift F z) * flatSign F (lift F z)
  have hB : IsMax (l+1) B := by
    rw [← he]
    refine ⟨hu.congr fun x => (hgu x).symm,?_⟩
    rw [← rel_toReal,show toReal B = _ from funext hgu]
    have h1 := card_le_card hsub
    rw [card_disjSum] at h1
    have h2 := le_card_sdiff (rel (param F (restr f F))) (relSet f)
    omega
  obtain ⟨e,σ,hσ⟩ := generic_unique (ih (l+1) (by omega) (by omega)) hB (by omega)
  let p : ι ⊕ (tree l).Index → ι := Sum.elim id e
  let s : ι ⊕ (tree l).Index → ℤˣ := Sum.elim (fun _ => 1) σ
  refine canonical_of_max_substitution hg ⟨hf,hN⟩ (by omega) p s ?_
  intro x
  have hw : (fun j => s j * x (p j)) = Sum.elim x (fun j => σ j * x (e j)) := by
    funext j
    cases j <;> simp [s,p]
  rw [hw,newFun_elim]
  split
  next hx =>
    have hbx : B x = G (fun j => σ j * x (e j)) := hσ x
    refine Eq.trans (b := flatSign F x * B x) ?_ (congrArg (flatSign F x * ·) hbx)
    simp only [B,lift_of_mem hx]
    rw [mul_left_comm, Int.units_mul_self, mul_one]
  next => rfl

theorem bad_no_localization (ih : ∀ j, 1 ≤ j → j < k+2 → UniqueAt j)
    (hb : Bad (k+2) f) {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (ht0 : 0 < eqCount F) (htk : eqCount F ≤ k+1) :
    ¬ DegLE (fun x => if x ∈ F then toReal f x else 0) (k+2) :=
  fun hd => hb.2 (flat_forces_canonical ih hb.1 hF ht0 htk hd)

end MaximalRelevantVariables.Uniqueness
open MaximalRelevantVariables.Uniqueness
#print axioms bad_no_localization
#print axioms bad_influence
#print axioms unique_through_four

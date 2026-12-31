module
public import MaximalRelevantVariables.Rows
/-! Auxiliary product and replacement arguments adapted from Lemma5.lean.
The original witness of the numerical lower bound is replaced by tree_leaf. -/
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness.Localization
open Finset
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma eqCount_le_of_subset {S T : Finset (ι → ℤˣ)} (hS : S.Nonempty) (hST : S ⊆ T) :
    eqCount T ≤ eqCount S := by
  have h1 := card_hull_mul hS
  have h2 := card_hull_mul (hS.mono hST)
  have h3 : (hull S).card ≤ (hull T).card := card_le_card (hull_mono hS hST)
  have hpos : 0 < (hull S).card := card_pos.mpr (hS.mono (subset_hull S))
  have h4 : (hull S).card * 2 ^ eqCount T ≤ (hull S).card * 2 ^ eqCount S :=
    calc (hull S).card * 2 ^ eqCount T ≤ (hull T).card * 2 ^ eqCount T :=
          Nat.mul_le_mul_right _ h3
      _ = (hull S).card * 2 ^ eqCount S := by rw [h1, h2]
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (Nat.le_of_mul_le_mul_left h4 hpos)

lemma one_le_eqCount {S : Finset (ι → ℤˣ)} (hS : S.Nonempty) (h : hull S ≠ univ) :
    1 ≤ eqCount S := by
  by_contra h0
  have h1 := card_hull_mul hS
  rw [show eqCount S = 0 by omega, pow_zero, mul_one] at h1
  exact h (eq_univ_of_card _ (h1.trans card_cube.symm))

section Prod

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The points of the cube on `ι ⊕ κ` whose two parts lie in `A` and in `B`. -/
def prodSet (A : Finset (ι → ℤˣ)) (B : Finset (κ → ℤˣ)) : Finset (ι ⊕ κ → ℤˣ) :=
  (A ×ˢ B).map (Equiv.sumArrowEquivProdArrow ι κ ℤˣ).symm.toEmbedding

lemma mem_prodSet {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} {w : ι ⊕ κ → ℤˣ} :
    w ∈ prodSet A B ↔ (fun a => w (Sum.inl a)) ∈ A ∧ (fun b => w (Sum.inr b)) ∈ B := by
  rw [prodSet, mem_map_equiv, Equiv.symm_symm, mem_product]
  rfl

lemma card_prodSet (A : Finset (ι → ℤˣ)) (B : Finset (κ → ℤˣ)) :
    (prodSet A B).card = A.card * B.card := by
  rw [prodSet, card_map, card_product]

lemma prodSet_nonempty {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : (prodSet A B).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  exact ⟨Sum.elim x y, mem_prodSet.mpr ⟨hx, hy⟩⟩

lemma hull_prodSet_subset {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : hull (prodSet A B) ⊆ prodSet (hull A) (hull B) := by
  intro z hz
  rw [mem_hull] at hz
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨y₀, hy₀⟩ := hB
  rw [mem_prodSet, mem_hull, mem_hull]
  constructor
  · intro a b hab x hx
    have hlink : Linked (prodSet A B) (Sum.inl a) (Sum.inl b) := fun w hw w' hw' =>
      hab _ (mem_prodSet.mp hw).1 _ (mem_prodSet.mp hw').1
    exact hz _ _ hlink (Sum.elim x y₀) (mem_prodSet.mpr ⟨hx, hy₀⟩)
  · intro a b hab y hy
    have hlink : Linked (prodSet A B) (Sum.inr a) (Sum.inr b) := fun w hw w' hw' =>
      hab _ (mem_prodSet.mp hw).2 _ (mem_prodSet.mp hw').2
    exact hz _ _ hlink (Sum.elim x₀ y) (mem_prodSet.mpr ⟨hx₀, hy⟩)

/-- The equations of the two factors stay independent in a product. -/
lemma eqCount_prodSet {A : Finset (ι → ℤˣ)} {B : Finset (κ → ℤˣ)} (hA : A.Nonempty)
    (hB : B.Nonempty) : eqCount A + eqCount B ≤ eqCount (prodSet A B) := by
  have h1 := card_hull_mul hA
  have h2 := card_hull_mul hB
  have h3 := card_hull_mul (prodSet_nonempty hA hB)
  rw [Fintype.card_sum, pow_add] at h3
  have h4 : (hull (prodSet A B)).card ≤ (hull A).card * (hull B).card :=
    (card_le_card (hull_prodSet_subset hA hB)).trans_eq (card_prodSet _ _)
  have hpos : 0 < (hull A).card * (hull B).card :=
    Nat.mul_pos (card_pos.mpr (hA.mono (subset_hull A))) (card_pos.mpr (hB.mono (subset_hull B)))
  have h5 : (hull A).card * (hull B).card * 2 ^ (eqCount A + eqCount B) ≤
      (hull A).card * (hull B).card * 2 ^ eqCount (prodSet A B) :=
    calc (hull A).card * (hull B).card * 2 ^ (eqCount A + eqCount B)
        = ((hull A).card * 2 ^ eqCount A) * ((hull B).card * 2 ^ eqCount B) := by ring
      _ = (hull (prodSet A B)).card * 2 ^ eqCount (prodSet A B) := by rw [h1, h2, h3]
      _ ≤ (hull A).card * (hull B).card * 2 ^ eqCount (prodSet A B) :=
          Nat.mul_le_mul_right _ h4
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (Nat.le_of_mul_le_mul_left h5 hpos)

end Prod

/-! ### The functions `G_e` -/

/-- The points of the cube on two indices whose two signs are equal. -/
def pairEq : Finset (Fin 2 → ℤˣ) := univ.filter fun v => v 0 = v 1

lemma pairEq_nonempty : pairEq.Nonempty := ⟨fun _ => 1, by simp [pairEq]⟩

lemma one_le_eqCount_pairEq : 1 ≤ eqCount pairEq := by
  refine one_le_eqCount pairEq_nonempty fun h => ?_
  have hlink : Linked pairEq 0 1 := by
    intro x hx y hy
    simp only [pairEq, mem_filter, mem_univ, true_and] at hx hy
    rw [hx, hy, Int.units_mul_self, Int.units_mul_self]
  have hz : (fun j : Fin 2 => if j = 0 then (1 : ℤˣ) else -1) ∈ hull pairEq := by
    rw [h]
    exact mem_univ _
  have h1 := mem_hull.mp hz 0 1 hlink (fun _ => 1) (by simp [pairEq])
  simp at h1

section Switch

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma switch_update_xl (G : (κ → ℤˣ) → ℤˣ) (w : SwitchIdx κ → ℤˣ) (i : κ) (v : ℤˣ) :
    switch G (Function.update w (Sum.inl (Sum.inl i)) v) =
      if w (Sum.inr 0) = w (Sum.inr 1) then
        w (Sum.inr 0) * G (Function.update (fun a => w (Sum.inl (Sum.inl a))) i v)
      else w (Sum.inr 0) * G (fun a => w (Sum.inl (Sum.inr a))) := by
  have h0 : Function.update w (Sum.inl (Sum.inl i)) v (Sum.inr 0) = w (Sum.inr 0) :=
    Function.update_of_ne Sum.inr_ne_inl _ _
  have h1 : Function.update w (Sum.inl (Sum.inl i)) v (Sum.inr 1) = w (Sum.inr 1) :=
    Function.update_of_ne Sum.inr_ne_inl _ _
  have hx : (fun a => Function.update w (Sum.inl (Sum.inl i)) v (Sum.inl (Sum.inl a))) =
      Function.update (fun a => w (Sum.inl (Sum.inl a))) i v := by
    funext a
    by_cases ha : a = i
    · subst ha
      simp
    · rw [Function.update_of_ne ha, Function.update_of_ne (by simpa using ha)]
  have hy : (fun a => Function.update w (Sum.inl (Sum.inl i)) v (Sum.inl (Sum.inr a))) =
      fun a => w (Sum.inl (Sum.inr a)) := by
    funext a
    exact Function.update_of_ne (by simp) _ _
  unfold switch
  rw [h0, h1, hx, hy]

lemma supp_deriv_switch_subset (G : (κ → ℤˣ) → ℤˣ) (i : κ) :
    supp (deriv (Sum.inl (Sum.inl i)) (toReal (switch G))) ⊆
      prodSet (prodSet (supp (deriv i (toReal G))) univ) pairEq := by
  intro w hw
  rw [mem_supp, deriv_toReal, switch_update_xl, switch_update_xl] at hw
  rw [mem_prodSet, mem_prodSet, mem_supp, deriv_toReal]
  split_ifs at hw with hst
  · rw [sgn_mul, sgn_mul] at hw
    refine ⟨⟨fun h => hw ?_, mem_univ _⟩, by simp [pairEq, hst]⟩
    linear_combination sgn (w (Sum.inr 0)) * h
  · rw [sub_self, zero_div] at hw
    exact absurd rfl hw

end Switch
/-- Use the very same tree as in Canonical, so the new coordinates can be
substituted back by the quotient embedding. -/
lemma tree_leaf (n : ℕ) :
    ∃ i : (tree n).Index, i ∈ relSet (tree n).eval ∧
      n ≤ eqCount (supp (deriv i (toReal (tree n).eval))) := by
  induction n with
  | zero => exact ⟨(),mem_relSet.mpr (tree_all_relevant 0 ()),Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨i,hi,hc⟩ := ih
    let G := (tree n).eval
    have hrel : Sum.inl (Sum.inl i) ∈ relSet (switch G) :=
      mem_relSet.mpr (isRel_switch_xl (mem_relSet.mp hi))
    refine ⟨Sum.inl (Sum.inl i),hrel,?_⟩
    change n+1 ≤ eqCount (supp (deriv (Sum.inl (Sum.inl i)) (toReal (switch G))))
    change n ≤ eqCount (supp (deriv i (toReal G))) at hc
    have hne : (supp (deriv (Sum.inl (Sum.inl i)) (toReal (switch G)))).Nonempty := by
      obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv _ _).mp (mem_relSet.mp hrel)
      exact ⟨w, mem_supp.mpr hw⟩
    have hneG : (supp (deriv i (toReal G))).Nonempty := by
      obtain ⟨w, hw⟩ := (isRel_iff_exists_deriv G i).mp (mem_relSet.mp hi)
      exact ⟨w, mem_supp.mpr hw⟩
    have hU : (univ : Finset ((tree n).Index → ℤˣ)).Nonempty := univ_nonempty
    have h1 := eqCount_le_of_subset hne (supp_deriv_switch_subset G i)
    have h2 := eqCount_prodSet (prodSet_nonempty hneG hU) pairEq_nonempty
    have h3 := eqCount_prodSet hneG hU
    have h4 := one_le_eqCount_pairEq
    omega

/-! ### Replacing the parameter function of `f 1_F` by `G_e` -/

section NewFun

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The sign `∏ x_b` over the indices which are not chosen; on `F` its value is `u_F`. -/
noncomputable def flatSign (F : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ℤˣ :=
  ∏ b ∈ univ.filter (fun b => rep F b ≠ b), x b

lemma sgn_flatSign {F : Finset (ι → ℤˣ)} {x : ι → ℤˣ} (hx : x ∈ F) :
    sgn (flatSign F x) = uFlat F x := by
  rw [uFlat_of_mem hx, flatSign]
  simp only [sgn, Units.coe_prod, Int.cast_prod]

/-- The function `f 1_F`. -/
noncomputable def restr (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (x : ι → ℤˣ) : ℝ :=
  if x ∈ F then toReal f x else 0

/-- The function `f (1 - 1_F) + u_F G`, with `G` on new variables. -/
noncomputable def newFun (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ))
    (G : (κ → ℤˣ) → ℤˣ) (w : ι ⊕ κ → ℤˣ) : ℤˣ :=
  if (fun a => w (Sum.inl a)) ∈ F then
    flatSign F (fun a => w (Sum.inl a)) * G (fun b => w (Sum.inr b))
  else f (fun a => w (Sum.inl a))

lemma newFun_elim (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (G : (κ → ℤˣ) → ℤˣ)
    (x : ι → ℤˣ) (y : κ → ℤˣ) :
    newFun f F G (Sum.elim x y) = if x ∈ F then flatSign F x * G y else f x := rfl

lemma toReal_newFun {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (G : (κ → ℤˣ) → ℤˣ) (w : ι ⊕ κ → ℤˣ) :
    toReal (newFun f F G) w =
      (toReal f (fun a => w (Sum.inl a)) - restr f F (fun a => w (Sum.inl a))) +
        uFlat F (fun a => w (Sum.inl a)) * toReal G (fun b => w (Sum.inr b)) := by
  by_cases hx : (fun a => w (Sum.inl a)) ∈ F
  · simp only [toReal, newFun, restr, ite_eq_left hx, sgn_mul, sgn_flatSign hx]
    ring
  · simp only [toReal, newFun, restr, ite_eq_right hx, uFlat_of_notMem hF hx]
    ring

lemma degLE_newFun {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {d e : ℕ} (hf : DegLE (toReal f) d) (hdeg : DegLE (restr f F) d)
    (hG : DegLE (toReal G) e) (hd : eqCount F + e ≤ d) : DegLE (toReal (newFun f F G)) d := by
  have h1 : DegLE (fun x => toReal f x - restr f F x) d :=
    (hf.add (hdeg.const_mul (-1))).congr fun x => by ring
  have h2 := (h1.comp_embedding (Function.Embedding.inl : ι ↪ ι ⊕ κ)).add
    ((((degLE_uFlat F).comp_embedding (Function.Embedding.inl : ι ↪ ι ⊕ κ)).mul
      (hG.comp_embedding (Function.Embedding.inr : κ ↪ ι ⊕ κ))).mono hd)
  exact h2.congr fun w => (toReal_newFun hF G w).symm

lemma rel_newFun_inr {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {b : κ} (hb : b ∈ relSet G) : Sum.inr b ∈ relSet (newFun f F G) := by
  obtain ⟨y, hy⟩ := mem_relSet.mp hb
  obtain ⟨x₀, hx₀⟩ := hF.1
  refine mem_relSet.mpr ⟨Sum.elim x₀ y, ?_⟩
  rw [Sum.elim_inr, Sum.update_elim_inr, newFun_elim, newFun_elim, ite_eq_left hx₀,
    ite_eq_left hx₀]
  exact fun h => hy (mul_left_cancel h)

lemma rel_newFun_of_mem_eqIdx {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {G : (κ → ℤˣ) → ℤˣ} {y₁ y₂ : κ → ℤˣ} (hG : G y₁ ≠ G y₂) {j : ι} (hj : j ∈ eqIdx F) :
    Sum.inl j ∈ relSet (newFun f F G) := by
  obtain ⟨b, hbj, hlink⟩ := mem_eqIdx.mp hj
  obtain ⟨x₀, hx₀⟩ := hF.1
  have hflip : Function.update x₀ j (-x₀ j) ∉ F := by
    intro h
    have h1 := hlink _ h x₀ hx₀
    rw [Function.update_self, Function.update_of_ne hbj, neg_mul] at h1
    exact neg_units_ne_self _ h1
  obtain ⟨y, hy⟩ : ∃ y, flatSign F x₀ * G y ≠ f (Function.update x₀ j (-x₀ j)) := by
    by_contra h
    push Not at h
    exact hG (mul_left_cancel ((h y₁).trans (h y₂).symm))
  refine mem_relSet.mpr ⟨Sum.elim x₀ y, ?_⟩
  rw [Sum.elim_inl, Sum.update_elim_inl, newFun_elim, newFun_elim, ite_eq_right hflip,
    ite_eq_left hx₀]
  exact fun h => hy h.symm

lemma rel_newFun_of_notMem {f : (ι → ℤˣ) → ℤˣ} {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    (G : (κ → ℤˣ) → ℤˣ) {j : ι} (hjF : j ∉ eqIdx F) (hjf : j ∈ relSet f)
    (hju : j ∉ rel (param F (restr f F))) : Sum.inl j ∈ relSet (newFun f F G) := by
  obtain ⟨x, hx⟩ := mem_relSet.mp hjf
  have hmem : ∀ z, flip j z ∈ F ↔ z ∈ F := fun z => by
    have h := flip_mem_hull_iff hF.1 hjF (x := z)
    rwa [hF.2] at h
  have hφ0 : ∀ z, z ∉ F → restr f F z = 0 := fun z hz => ite_eq_right hz
  have hxF : x ∉ F := by
    intro hxF
    have hfx : flip j x ∈ F := (hmem x).mpr hxF
    have h1 : uFlat F (flip j x) = uFlat F x := dependsOn_uFlat F _ _ fun a ha => by
      have haj : a ≠ j := fun h => hjF (h ▸ ha)
      exact Function.update_of_ne haj _ _
    have h2 : param F (restr f F) (flip j x) = param F (restr f F) x :=
      dependsOn_rel _ _ _ fun a ha => by
        have haj : a ≠ j := fun h => hju (h ▸ ha)
        exact Function.update_of_ne haj _ _
    have h3 := eq_uFlat_mul_param hF hφ0 (flip j x)
    rw [h1, h2, ← eq_uFlat_mul_param hF hφ0 x] at h3
    simp only [restr, toReal, hfx, hxF, ite_true] at h3
    exact hx (sgn_injective h3)
  have hfx : Function.update x j (-x j) ∉ F := (hmem x).not.mpr hxF
  obtain ⟨y⟩ : Nonempty (κ → ℤˣ) := ⟨fun _ => 1⟩
  refine mem_relSet.mpr ⟨Sum.elim x y, ?_⟩
  rw [Sum.elim_inl, Sum.update_elim_inl, newFun_elim, newFun_elim, ite_eq_right hfx,
    ite_eq_right hxF]
  exact hx

lemma deriv_newFun_elim (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ)) (G : (κ → ℤˣ) → ℤˣ)
    (b : κ) (x : ι → ℤˣ) (y : κ → ℤˣ) :
    deriv (Sum.inr b) (toReal (newFun f F G)) (Sum.elim x y) =
      if x ∈ F then sgn (flatSign F x) * deriv b (toReal G) y else 0 := by
  rw [deriv_toReal, deriv_toReal, Sum.update_elim_inr, Sum.update_elim_inr, newFun_elim,
    newFun_elim]
  split_ifs
  · rw [sgn_mul, sgn_mul]
    ring
  · ring

lemma supp_deriv_newFun_subset (f : (ι → ℤˣ) → ℤˣ) (F : Finset (ι → ℤˣ))
    (G : (κ → ℤˣ) → ℤˣ) (b : κ) :
    supp (deriv (Sum.inr b) (toReal (newFun f F G))) ⊆ prodSet F (supp (deriv b (toReal G))) := by
  intro w hw
  have hw' : Sum.elim (fun a => w (Sum.inl a)) (fun c => w (Sum.inr c)) = w :=
    Sum.elim_comp_inl_inr w
  rw [mem_supp, ← hw', deriv_newFun_elim] at hw
  rw [mem_prodSet, mem_supp]
  by_cases hx : (fun a => w (Sum.inl a)) ∈ F
  · rw [ite_eq_left hx] at hw
    exact ⟨hx, right_ne_zero_of_mul hw⟩
  · rw [ite_eq_right hx] at hw
    exact absurd rfl hw

end NewFun
end MaximalRelevantVariables.Uniqueness.Localization
#print axioms MaximalRelevantVariables.Uniqueness.Localization.tree_leaf

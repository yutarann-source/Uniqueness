module

public import MaximalRelevantVariables.Construction

public section

namespace MaximalRelevantVariables.Uniqueness

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every exclusive original coordinate witnesses disappearance on the opposite side.
The fresh copy lives in the right summand. -/
theorem disappearing (f : (ι → ℤˣ) → ℤˣ) {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    {j : ι} (hj : j ∈ onlyOn f a b ε) :
    let G := dbl a b ε (onlyOn f a b ε) f
    Sum.inl j ∈ relSet G ∧
    Sum.inl j ∉ relSet (onSide (Sum.inl a) (Sum.inl b) (-ε) G) := by
  have ha := notMem_onlyOn_left f a b ε
  have hb := notMem_onlyOn_right f a b ε
  have hja : j ≠ a := fun e => ha (e ▸ hj)
  have hjb : j ≠ b := fun e => hb (e ▸ hj)
  refine ⟨(inl_mem_relSet_dbl_of_ne f hab ε ha hb hja hjb).mpr
    (onlyOn_subset f a b ε hj), ?_⟩
  rw [mem_relSet, isRel_onSide_iff _ ((show (Sum.inl a : ι ⊕ ↥(onlyOn f a b ε)) ≠ Sum.inl b by simpa using hab)) _
    (by simpa using hja) (by simpa using hjb)]
  rintro ⟨w, hw, hne⟩
  have h : w (Sum.inl a) * w (Sum.inl b) ≠ ε := by rw [hw]; exact neg_units_ne_self ε
  apply hne
  rw [flip, dbl_update_inl_of_mem f ε ha hb hj, ite_eq_right h, dbl_of_mul_ne f h]

/-- The factor on the representative cube is Boolean everywhere, even when
the original function vanishes outside the flat. -/
theorem boolean_quotient {F : Finset (ι → ℤˣ)} (hF : IsFlat F)
    {p Q : (ι → ℤˣ) → ℝ} {e : ℕ} (hp : DegLE p (eqCount F + e))
    (hQ : DegLE Q (eqCount F))
    (hs : ∀ x, Q x ^ 2 = if x ∈ F then 1 else 0)
    (ht : ∀ x, p x ^ 2 = if x ∈ F then 1 else 0) :
    ∃ W : (ι → ℤˣ) → ℤˣ, DegLE (toReal W) e ∧
      DependsOn (toReal W) (reps F) ∧ ∀ x, p x = Q x * toReal W x := by
  classical
  have hz : ∀ x, x ∉ F → p x = 0 := by
    intro x hx
    have := ht x
    rw [ite_eq_right hx] at this
    nlinarith
  have hd := (degLE_iff_param hF hz e).mp hp
  have hsq (x : ι → ℤˣ) : param F p x ^ 2 = 1 := by
    rw [param, mul_pow, ht, uFlat_sq hF, ite_eq_left (lift_mem hF x), one_mul]
  let w : (ι → ℤˣ) → ℤˣ := fun x => if param F p x = 1 then 1 else -1
  have hw : toReal w = param F p := by
    funext x
    simp only [toReal, w]
    split
    next h => rw [sgn_one, h]
    next h =>
      rw [sgn_neg, sgn_one]
      rcases sq_eq_one_iff.mp (hsq x) with h1 | h1
      · contradiction
      · exact h1.symm
  rcases eq_uFlat_of_sq hF hQ hs with h | h
  · refine ⟨w, by rwa [hw], by rw [hw]; exact dependsOn_param _ _, fun x => ?_⟩
    rw [hw, h]
    exact eq_uFlat_mul_param hF hz x
  · have hn : toReal (fun x => -w x) = fun x => -param F p x := by
      rw [← hw]
      funext x
      exact sgn_neg _
    refine ⟨fun x => -w x, ?_, ?_, fun x => ?_⟩
    · rw [hn]
      exact (hd.const_mul (-1)).congr fun x => by ring
    · rw [hn]
      intro x y he
      exact congrArg Neg.neg (dependsOn_param F p x y he)
    · rw [hn, h, neg_mul_neg]
      exact eq_uFlat_mul_param hF hz x


/-- A nonempty exclusive side forces both selectors to be relevant as well. -/
theorem node_support {f : (ι → ℤˣ) → ℤˣ} {a b : ι} (hab : a ≠ b) (ε : ℤˣ)
    (hne : (onlyOn f a b ε).Nonempty) :
    {a,b} ∪ onlyOn f a b ε ∪ onlyOn f a b (-ε) ⊆ relSet f := by
  have hex (δ : ℤˣ) : onlyOn f a b δ ⊆ relSet f := by
    intro i hi
    have hia : i ≠ a := fun e => notMem_onlyOn_left f a b δ (e ▸ hi)
    have hib : i ≠ b := fun e => notMem_onlyOn_right f a b δ (e ▸ hi)
    obtain ⟨x, _, hx⟩ := (isRel_onSide_iff f hab δ hia hib).mp
      (mem_relSet.mp (onlyOn_subset f a b δ hi))
    exact mem_relSet.mpr ⟨x, hx⟩
  obtain ⟨j, hj⟩ := hne
  obtain ⟨x, hx⟩ := (isRel_iff_exists_deriv f j).mp (mem_relSet.mp (hex ε hj))
  have hs : (supp (deriv j (toReal f))).Nonempty := ⟨x, mem_supp.mpr hx⟩
  have hl : Linked (supp (deriv j (toReal f))) a b :=
    fun _ hy _ hz => (side_of_mem_onlyOn hab hj hy).trans (side_of_mem_onlyOn hab hj hz).symm
  have hr : rel (deriv j (toReal f)) ⊆ relSet f := by
    rw [Sec6.rel_deriv_eq_nbr]
    exact nbr_subset_relSet f j
  refine union_subset (union_subset ?_ (hex ε)) (hex (-ε))
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hr (mem_rel_of_linked hab hl hs)
  · exact hr (mem_rel_of_linked hab.symm hl.symm hs)

variable {n d m : ℕ} {u G f : BooleanFunction n} {H Q : Cube n → ℝ}

/-- The outer contribution is unchanged under a signed change of subtree inputs. -/
@[expose] def Outside (u : BooleanFunction n) (H : Cube n → ℝ) : Prop :=
  ∀ x y, (∀ i ∉ relSet u, x i = y i) → H x = H y

/-- Average the doubled tree with the same tree after a local sign reversal.
This avoids any assumption about the degree of the product Q times u. -/
theorem outside_pure (hd : 1 ≤ d) (hg : Canonical G d) (hu : Canonical u m)
    (hH : Outside u H) (hQ : Outside u Q)
    (hG : ∀ x, toReal G x = H x + Q x * toReal u x) : PureLevel H d := by
  have hs : relSet u = relSet (fun x => -u x) := by
    ext i
    simp [mem_relSet, IsRel]
  obtain ⟨p, s, he, ho⟩ := local_change hu hu.neg hs
  have hp := hg.pure hd
  have hav := (hp.add (hp.rename p.toEmbedding s)).scale (1 / 2)
  have heq : H = fun x => (1 / 2 : ℝ) *
      (toReal G x + toReal G (fun i => s i * x (p i))) := by
    funext x
    let y : Cube n := fun i => s i * x (p i)
    have hxy : ∀ i ∉ relSet u, x i = y i := by
      intro i hi
      obtain ⟨h1,h2⟩ := ho i hi
      simp [y, h1, h2]
    have hn : toReal u y = -toReal u x := by
      change sgn (u (fun i => s i * x (p i))) = -sgn (u x)
      rw [he x, sgn_neg]
    change H x = 1 / 2 * (toReal G x + toReal G y)
    rw [hG x, hG y, ← hH x y hxy, ← hQ x y hxy, hn]
    ring
  rw [heq]
  exact hav

/-- Nonroot part of 4D after the identification of the node and recovery (24).
The quotient is constructed here, with its degree and support derived in the proof. -/
theorem nonroot_recovery {F : Finset (Cube n)} (hF : IsFlat F)
    (hm : 1 ≤ m) (depth : d = eqCount F + m) (hdepth : 0 < eqCount F)
    (ih : ∀ j, 1 ≤ j → j < d → UniqueAt j)
    (hf : DegLE (toReal f) d) (hg : Canonical G d) (hu : Canonical u m)
    (hH : Outside u H) (hQ : Outside u Q)
    (hG : ∀ x, toReal G x = H x + Q x * toReal u x)
    (hqdeg : DegLE Q (eqCount F)) (hsq : ∀ x, Q x ^ 2 = if x ∈ F then 1 else 0)
    (hon : ∀ x ∈ F, H x = 0) (hoff : ∀ x ∉ F, toReal f x = H x)
    (hsub : relSet u ⊆ relSet f) : Canonical f d := by
  have hp := outside_pure (by omega) hg hu hH hQ hG
  have hdH : DegLE H d := fun S hS => hp S (by omega)
  have hdiff : DegLE (fun x => toReal f x - H x) (eqCount F + m) := by
    rw [← depth]
    exact (hf.add (hdH.const_mul (-1))).congr fun x => by ring
  have hs : ∀ x, (toReal f x - H x) ^ 2 = if x ∈ F then 1 else 0 := by
    intro x
    split
    next hx => rw [hon x hx, sub_zero, toReal_sq]
    next hx => rw [hoff x hx, sub_self]; norm_num
  obtain ⟨W, hw, _, hwEq⟩ := boolean_quotient hF hdiff hqdeg hsq hs
  have hfw (x) : toReal f x = H x + Q x * toReal W x := by linarith [hwEq x]
  have hwsub : relSet u ⊆ relSet W := by
    intro i hi
    obtain ⟨x, hx⟩ := mem_relSet.mp (hsub hi)
    refine mem_relSet.mpr ⟨x, ?_⟩
    change W (flip i x) ≠ W x
    intro he
    have hc : ∀ j ∉ relSet u, flip i x j = x j := by
      intro j hj
      exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    apply hx
    apply sgn_injective
    change toReal f (flip i x) = toReal f x
    rw [hfw, hfw x, hH _ _ hc, hQ _ _ hc, toReal, he]
    rfl
  have hr : R m = 3 * 2 ^ (m - 1) - 2 := theorem_1.2 m hm
  have hcard : (relSet u).card = R m := by rw [← relevantSet_eq_relSet, hu.count, hr]
  obtain ⟨hrel, hcan⟩ := classify_saturated W hw (relSet u) hcard hwsub hr
    (ih m hm (by omega))
  obtain ⟨p, s, he, ho⟩ := local_change hu hcan hrel
  obtain ⟨l, σ, hl⟩ := hg
  refine ⟨l.trans p.toEmbedding, fun i => σ i * s (l i), fun x => ?_⟩
  let y : Cube n := fun i => s i * x (p i)
  have hxy : ∀ i ∉ relSet u, x i = y i := by
    intro i hi
    obtain ⟨h1,h2⟩ := ho i hi
    simp [y, h1, h2]
  have hfy : f x = G y := by
    apply sgn_injective
    change toReal f x = toReal G y
    have hy : u y = W x := he x
    rw [hfw, hG, ← hH x y hxy, ← hQ x y hxy, toReal, toReal, hy]
  exact hfy.trans ((hl y).trans (by simp [y, mul_assoc]))

/-- The diagonal averages differ by twice the mixed derivative.
Here p and n are the two slices on a=b, and u,v are those on a=-b. -/
theorem mixed_recovery {a b : Fin n} (hd : 2 ≤ d) (hf : DegLE (toReal f) d)
    (hp : PureLevel H d) (ht : ∀ x, H x = 0 ∨ H x = 1 ∨ H x = -1)
    (havg : ∀ x, (toReal f (Function.update (Function.update x b 1) a 1) +
      toReal f (Function.update (Function.update x b (-1)) a (-1))) / 2 = H x)
    (x : Cube n) (hx : H x ≠ 0) :
    toReal f (Function.update (Function.update x b 1) a (-1)) = H x ∧
    toReal f (Function.update (Function.update x b (-1)) a 1) = H x := by
  let u := fun y : Cube n => f (Function.update (Function.update y b 1) a (-1))
  let v := fun y : Cube n => f (Function.update (Function.update y b (-1)) a 1)
  apply recover_outside hd H u v hp ht _ x hx
  have hm := ((hf.deriv a).deriv b).const_mul 2
  rw [show d - 1 - 1 = d - 2 by omega] at hm
  refine hm.congr fun y => ?_
  rw [← havg y]
  simp only [deriv, toReal, u, v]
  ring

/-- At the root, opposite slices imply the vanishing of the constant part A. -/
theorem root_average_zero (g : BooleanFunction n) (b : Fin n) (Y : Finset (Fin n))
    (hb : b ∉ Y) (hy : Y.card = R m) (hs : Y ⊆ relSet g)
    (hd : DegLE (toReal (fun x => x b * g x)) m) (x : Cube n) :
    (toReal g (Function.update x b 1) + toReal g (Function.update x b (-1))) / 2 = 0 := by
  have h := opposite_slices g b Y hb hy hs hd (Function.update x b 1)
  rw [flip, Function.update_self, Function.update_idem] at h
  rw [toReal, toReal, h, sgn_neg]
  ring

/-- Root case from the positive branch alone. The identity
b f₋ = U - 2 D_a f supplies the missing degree estimate directly. -/
theorem root_from_positive {k : ℕ} {a b : Fin n} (hab : a ≠ b)
    (hu : Canonical u (k + 1))
    (hplus : ∀ x, onSide a b 1 f x = x b * u x)
    (hx : relSet u = onlyOn f a b 1) (hmx : IsMax (k + 2) f)
    (ih : UniqueAt (k + 1)) : Canonical f (k + 2) := by
  let g := onSide a b (-1) f
  let Y := onlyOn f a b (-1)
  have he (x : Cube n) : toReal (fun y => y b * g y) x =
      toReal u x + -2 * deriv a (toReal f) x := by
    have h := hplus x
    simp only [onSide, one_mul] at h
    change sgn (x b * f (Function.update x a (-1 * x b))) = _
    rw [deriv]
    simp only [toReal]
    rcases Int.units_eq_one_or (x b) with hsign | hsign <;>
      rw [hsign] at h ⊢ <;> simp [h, sgn_neg] <;> ring
  have hd : DegLE (toReal (fun x => x b * g x)) (k + 1) := by
    have hu' := (degree_le_iff u (k + 1)).mp (hu.exact_degree (by omega)).le
    exact (hu'.add ((hmx.1.deriv a).const_mul (-2))).congr fun x => (he x).symm
  have hr : R (k + 1) = 3 * 2 ^ k - 2 := theorem_1.2 (k + 1) (by omega)
  have hy : Y.card = R (k + 1) := by
    unfold Y
    rw [← card_onlyOn_eq f hmx hab, ← hx, ← relevantSet_eq_relSet, hu.count, hr, Nat.add_sub_cancel]
  refine root_recovery f u g hab hu ?_ Y hy (onlyOn_subset f a b (-1)) ?_ ?_ ?_ hd hr ih
  · intro x
    split
    next h =>
      have h1 := hplus x
      simp only [onSide, one_mul, ← h, Function.update_eq_self] at h1
      exact h1
    next h =>
      change f x = f (Function.update x a (-1 * x b))
      rw [neg_one_mul, ← Int.units_ne_iff_eq_neg.mp h, Function.update_eq_self]
  · rw [hx]
    exact Disjoint.mono_right (onlyOn_subset f a b (-1)) (disjoint_onlyOn f a b 1)
  · rw [hx, mem_union]
    exact not_or.mpr ⟨notMem_onlyOn_left _ _ _ _, notMem_onlyOn_left _ _ _ _⟩
  · rw [hx, mem_union]
    exact not_or.mpr ⟨notMem_onlyOn_right _ _ _ _, notMem_onlyOn_right _ _ _ _⟩

/-- Combine (20) through (24) with the nonroot case on the same cube.
The canonical doubled tree has been relabeled so its fresh copy occupies Y. -/
theorem nonroot_from_positive {F : Finset (Cube n)} {a b : Fin n} (hab : a ≠ b)
    (hne : (onlyOn f a b 1).Nonempty)
    (hF : IsFlat F) (hm : 1 ≤ m) (depth : d = eqCount F + m) (hdepth : 0 < eqCount F)
    (ih : ∀ j, 1 ≤ j → j < d → UniqueAt j)
    (hf : DegLE (toReal f) d) (hg : Canonical G d) (hu : Canonical u m)
    (hH : Outside u H) (hQ : Outside u Q)
    (hG : ∀ x, toReal G x = H x + Q x * toReal u x)
    (hqdeg : DegLE Q (eqCount F)) (hsq : ∀ x, Q x ^ 2 = if x ∈ F then 1 else 0)
    (hon : ∀ x ∈ F, H x = 0)
    (hs : relSet u = {a,b} ∪ onlyOn f a b 1 ∪ onlyOn f a b (-1))
    (hplus : ∀ x, x a = x b → f x = G x)
    (havg : ∀ x, (toReal f (Function.update (Function.update x b 1) a 1) +
      toReal f (Function.update (Function.update x b (-1)) a (-1))) / 2 = H x) :
    Canonical f d := by
  refine nonroot_recovery hF hm depth hdepth ih hf hg hu hH hQ hG hqdeg hsq hon ?_
    (by rw [hs]; exact node_support hab 1 hne)
  have he (y) (hy : y ∉ F) : toReal G y = H y := by
    have h := hsq y
    rw [ite_eq_right hy] at h
    rw [hG, show Q y = 0 by nlinarith, zero_mul, add_zero]
  have ht (y) : H y = 0 ∨ H y = 1 ∨ H y = -1 := by
    by_cases hy : y ∈ F
    · exact Or.inl (hon y hy)
    · rw [← he y hy]
      exact Or.inr (sgn_eq_one_or _)
  intro x hx
  by_cases habx : x a = x b
  · rw [toReal, hplus x habx]
    exact he x hx
  have hn : H x ≠ 0 := by rw [← he x hx]; exact sgn_ne_zero _
  have hp := outside_pure (by omega) hg hu hH hQ hG
  obtain ⟨hl, hr⟩ := mixed_recovery (a := a) (b := b) (by omega) hf hp ht havg x hn
  have ha := Int.units_ne_iff_eq_neg.mp habx
  rcases Int.units_eq_one_or (x b) with hb | hb
  · rw [hb] at ha
    rw [show Function.update x b 1 = x by rw [← hb, Function.update_eq_self], ← ha, Function.update_eq_self] at hl
    exact hl
  · rw [hb, neg_neg] at ha
    rw [← hb, Function.update_eq_self, ← ha, Function.update_eq_self] at hr
    exact hr

end MaximalRelevantVariables.Uniqueness

open MaximalRelevantVariables.Uniqueness
#print axioms disappearing
#print axioms boolean_quotient
#print axioms outside_pure
#print axioms nonroot_recovery
#print axioms node_support
#print axioms mixed_recovery
#print axioms root_average_zero
#print axioms root_from_positive
#print axioms nonroot_from_positive

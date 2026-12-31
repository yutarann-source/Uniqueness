module
public import MaximalRelevantVariables.Rows
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k c m : ℕ}
  {f : (ι → ℤˣ) → ℤˣ} {a b : ι}

/-- A Boolean function on one side, divided by the surviving selector. -/
def sideChild (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (q : ℤˣ) :=
  fun x : ι → ℤˣ => q * x b * onSide a b q f x

noncomputable def maskedSide (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (q : ℤˣ) :=
  fun x : ι → ℤˣ => if x a = q * x b then toReal f x else 0

lemma sideChild_deg (hab : a ≠ b) {q : ℤˣ} (h : DegLE (maskedSide f a b q) (k+1)) :
    DegLE (toReal (sideChild f a b q)) k := by
  refine ((h.deriv a).const_mul 2).congr fun x => ?_
  simp only [deriv, maskedSide, Function.update_self,Function.update_of_ne hab.symm,
    toReal, sideChild,onSide,sgn_mul]
  rcases Int.units_eq_one_or (q * x b) with he | he
  · rw [← sgn_mul q (x b), he, sgn_one, ite_eq_left rfl,
      ite_eq_right (neg_units_ne_self 1)]
    ring
  · rw [← sgn_mul q (x b), he, sgn_neg, sgn_one, ite_eq_right (units_ne_neg_self 1),
      ite_eq_left rfl]
    ring

omit [Fintype ι] in
lemma switch_fact (a b : ι) (f : (ι → ℤˣ) → ℤˣ) (x : ι → ℤˣ) :
    f x = if x a = x b then x a * sideChild f a b 1 x else x a * sideChild f a b (-1) x := by
  have act (q : ℤˣ) (he : x a = q * x b) : f x = x a * sideChild f a b q x := by
    unfold sideChild onSide
    rw [← he,Function.update_eq_self,← mul_assoc,Int.units_mul_self,one_mul]
  split
  next h => exact act 1 (by simpa using h)
  next h => exact act (-1) (by simpa using Int.units_ne_iff_eq_neg.mp h)

lemma max_switch (hf : IsMax (k+2) f) (hab : a ≠ b)
    (hdeg : ∀ q, DegLE (maskedSide f a b q) (k+2))
    (ih : UniqueAt (k+1)) : CanonicalOn f (k+2) := by
  let U := sideChild f a b 1
  let V := sideChild f a b (-1)
  have he (x) : f x = if x a = x b then x a * U x else x a * V x := switch_fact a b f x
  have sub : relSet f ⊆ ({a,b} : Finset _) ∪ (relSet U ∪ relSet V) := by
    intro i hi
    by_contra hn
    rw [mem_union,not_or,mem_union,not_or] at hn
    have ha : a ≠ i := fun e => hn.1 (by simp [e])
    have hb : b ≠ i := fun e => hn.1 (by simp [e])
    obtain ⟨x,hx⟩ := mem_relSet.mp hi
    apply hx
    change f (flip i x) = f x
    have hu : U (flip i x) = U x := by
      by_contra hn'
      exact hn.2.1 (mem_relSet.mpr ⟨x,hn'⟩)
    have hv : V (flip i x) = V x := by
      by_contra hn'
      exact hn.2.2 (mem_relSet.mpr ⟨x,hn'⟩)
    rw [he,he x,hu,hv,show flip i x a = _ from Function.update_of_ne ha _ _,
      show flip i x b = _ from Function.update_of_ne hb _ _]
  have du : DegLE (toReal U) (k+1) := sideChild_deg hab (hdeg 1)
  have dv : DegLE (toReal V) (k+1) := sideChild_deg hab (hdeg (-1))
  have cu := card_relSet_le_R U du
  have cv := card_relSet_le_R V dv
  have recR : R (k+2) = 2 + 2 * R (k+1) := by
    rw [R_eq_maxRelevant,R_eq_maxRelevant,theorem_1.2 _ (by omega),theorem_1.2 _ (by omega)]
    rw [show k+2-1 = k+1 by omega,Nat.add_sub_cancel,pow_succ]
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have lower := card_le_card sub
  rw [hf.2,recR] at lower
  have u1 := card_union_le ({a,b} : Finset _) (relSet U ∪ relSet V)
  have u2 := card_union_le (relSet U) (relSet V)
  rw [card_pair hab] at u1
  have dis : Disjoint (relSet U) (relSet V) := card_union_eq_card_add_card.mp (by omega)
  have fresh : Disjoint ({a,b} : Finset _) (relSet U ∪ relSet V) :=
    card_union_eq_card_add_card.mp (by rw [card_pair hab];omega)
  let e := Fintype.equivFin ι
  have child (g : (ι → ℤˣ) → ℤˣ) (dg : DegLE (toReal g) (k+1))
      (cg : (relSet g).card = R (k+1)) : Canonical (comap e g) (k+1) := by
    apply ih
    · exact (degree_le_iff _ _).mpr (dg.comap e)
    · rw [relevantSet_eq_relSet,card_relSet_comap,cg,R_eq_maxRelevant,theorem_1.2 _ (by omega)]
  apply of_comap e
  have d : Disjoint (relSet (comap e U)) (relSet (comap e V)) := by
    rw [relSet_comap,relSet_comap]
    exact (Finset.disjoint_map _).mpr dis
  have fr (i) (hi : i ∈ ({a,b} : Finset _)) :
      e i ∉ relSet (comap e U) ∪ relSet (comap e V) := by
    rw [relSet_comap,relSet_comap,← Finset.map_union]
    intro h
    apply disjoint_left.mp fresh hi
    simpa using (mem_map_equiv.mp h)
  have g := graft (child U du (by omega)) (child V dv (by omega)) d (e.injective.ne hab)
    (fr a (by simp)) (fr b (by simp))
  have eq : comap e f = (fun x => if x (e a) = x (e b) then x (e a) * comap e U x else
      x (e a) * comap e V x) := funext fun x => he (fun i => x (e i))
  rw [eq]
  exact g

/-- Adapted from Lemma5.partition_deriv in the numerical proof. -/
lemma partition_deriv {k c m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℤˣ) → ℤˣ} (hf : DegLE (toReal f) (k + 1)) (P : Partition f c m) (hkc : k ≤ c)
    (j : Fin m) :
    DependsOn (deriv (P.idx j) (toReal f)) (eqIdx (P.A j)) ∧
      ∀ x ∈ P.A j, deriv (P.idx j) (toReal f) x ≠ 0 := by
  have hA := P.flat j
  have hD0 : ∀ x, x ∉ P.A j → deriv (P.idx j) (toReal f) x = 0 := by
    intro x hx
    by_contra h
    apply hx
    rw [P.eq_hull j]
    exact subset_hull _ (mem_supp.mpr h)
  have hdeg : DegLE (deriv (P.idx j) (toReal f)) (eqCount (P.A j) + 0) := by
    rw [P.eqCount_eq j, add_zero]
    exact (hf.deriv (P.idx j)).mono (by omega)
  have h0 := (degLE_iff_param hA hD0 0).mp hdeg
  have hconst : ∀ x, param (P.A j) (deriv (P.idx j) (toReal f)) x =
      fourier (param (P.A j) (deriv (P.idx j) (toReal f))) ∅ := fun x => by
    rw [fourier_expansion (param (P.A j) (deriv (P.idx j) (toReal f))) x,
      sum_eq_single ∅ (fun S _ hS => by
        rw [h0 S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS)), zero_mul]) (by simp),
      chi_empty, mul_one]
  have hDeq : ∀ x, deriv (P.idx j) (toReal f) x =
      uFlat (P.A j) x * fourier (param (P.A j) (deriv (P.idx j) (toReal f))) ∅ := fun x => by
    rw [eq_uFlat_mul_param hA hD0 x, hconst x]
  refine ⟨fun x y hxy => by rw [hDeq x, hDeq y, dependsOn_uFlat (P.A j) x y hxy],
    fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := (isRel_iff_exists_deriv f (P.idx j)).mp (mem_relSet.mp (P.idx_rel j))
  rw [hDeq] at hy
  rw [hDeq]
  have hu : uFlat (P.A j) x ≠ 0 := by
    intro h
    have h2 := uFlat_sq hA x
    rw [ite_eq_left hx, h] at h2
    norm_num at h2
  exact mul_ne_zero hu (right_ne_zero_of_mul hy)

/-- The relevant variables of `f` are the indices `i_j` and the indices of the equations. -/
lemma tight_partition {k c m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℤˣ) → ℤˣ} (hf : DegLE (toReal f) (k + 1)) (P : Partition f c m) (hkc : k ≤ c) :
    P.Z.card ≤ 2 * (m-1) ∧ (relSet f).card ≤ m + P.Z.card := by
  have hsub : relSet f ⊆ univ.image P.idx ∪ P.Z := by
    intro v hv
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hvi, hvZ⟩ := hcon
    obtain ⟨x, hx⟩ := mem_relSet.mp hv
    obtain ⟨j, hxj⟩ := P.cover x
    have hvj : v ∉ eqIdx (P.A j) := fun h => hvZ (mem_biUnion.mpr ⟨j, mem_univ j, h⟩)
    have hne : P.idx j ≠ v := fun h => hvi (mem_image.mpr ⟨j, mem_univ j, h⟩)
    obtain ⟨hdep, hnz⟩ := partition_deriv hf P hkc j
    have hflip : flip v x ∈ P.A j := by
      have h := flip_mem_hull_iff (P.flat j).1 hvj (x := x)
      rw [(P.flat j).2] at h
      exact h.mpr hxj
    have hD : deriv (P.idx j) (toReal f) (flip v x) = deriv (P.idx j) (toReal f) x :=
      hdep _ _ fun a ha => by
        have hav : a ≠ v := fun h => hvj (h ▸ ha)
        exact Function.update_of_ne hav _ _
    have h1 := toReal_eq_mul_deriv f (P.idx j) x (hnz x hxj)
    have h2 := toReal_eq_mul_deriv f (P.idx j) (flip v x) (hnz _ hflip)
    have h3 : flip v x (P.idx j) = x (P.idx j) := Function.update_of_ne hne _ _
    rw [hD, h3, ← h1] at h2
    exact hx (sgn_injective h2)
  have hi : (univ.image P.idx).card ≤ m := card_image_le.trans (by simp)
  exact ⟨P.card_Z_le,(card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hi _))⟩

lemma mask_degree (hf : DegLE (toReal f) (k+1)) (P : Partition f c m)
    (hkc : k ≤ c) (hl : ∀ j, Linked (P.A j) a b) (q : ℤˣ) :
    DegLE (maskedSide f a b q) (k+1) := by
  classical
  let J := univ.filter (fun j => ∃ x ∈ P.A j, x a = q * x b)
  let term (j : Fin m) (x : ι → ℤˣ) :=
    sgn (x (P.idx j)) * deriv (P.idx j) (toReal f) x
  have hd (j) : DegLE (term j) (k+1) := by
    have hg : DegLE (chi {P.idx j}) 1 := by simpa using degLE_chi {P.idx j}
    rw [add_comm]
    exact (hg.mul (hf.deriv (P.idx j))).congr fun x => by simp [term,chi_singleton]
  refine (DegLE.sum (s := J) (φ := term) (fun j _ => hd j)).congr fun x => ?_
  obtain ⟨i,hi⟩ := P.cover x
  have off (j) (hne : j ≠ i) : term j x = 0 := by
    have hz : deriv (P.idx j) (toReal f) x = 0 := by
      by_contra hn
      apply disjoint_left.mp (P.pairwiseDisjoint i j hne.symm) hi
      rw [P.eq_hull j]
      exact subset_hull _ (mem_supp.mpr hn)
    unfold term
    rw [hz,mul_zero]
  unfold maskedSide
  split
  next he =>
    have hj : i ∈ J := mem_filter.mpr ⟨mem_univ _,x,hi,he⟩
    rw [sum_eq_single_of_mem i hj (fun j _ h => off j h)]
    exact (toReal_eq_mul_deriv f _ x ((partition_deriv hf P hkc i).2 x hi)).symm
  next he =>
    apply sum_eq_zero
    intro j hj
    apply off
    rintro rfl
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hj).2
    exact he (units_mul_eq_iff_eq_mul.mp ((hl _ x hi y hy).trans (units_mul_eq_iff_eq_mul.mpr hy')))

end MaximalRelevantVariables.Uniqueness
open MaximalRelevantVariables.Uniqueness
#print axioms max_switch
#print axioms mask_degree
#print axioms tight_partition

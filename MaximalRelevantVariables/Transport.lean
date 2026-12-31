module
public import MaximalRelevantVariables.PathCell
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : (ι → ℤˣ) → ℤˣ} {m : ℕ} {a b : ι} {ε : ℤˣ}

def signedInput (f : (ι → ℤˣ) → ℤˣ) (e : ι ↪ κ) (s : ι → ℤˣ) :=
  fun x => f (sEmb e s x)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma canon_input (hf : CanonicalOn f m) (e : ι ↪ κ) (s : ι → ℤˣ) :
    CanonicalOn (signedInput f e s) m := by
  obtain ⟨l,r,h⟩ := hf
  refine ⟨l.trans e,fun i => r i * s (l i),fun x => ?_⟩
  rw [signedInput,h]
  simp only [sEmb,Function.Embedding.trans_apply,mul_assoc]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma canon_back (e : ι ≃ κ) (s : ι → ℤˣ)
    (hf : CanonicalOn (signedInput f e.toEmbedding s) m) : CanonicalOn f m := by
  have hh := canon_input hf e.symm.toEmbedding (fun i => s (e.symm i))
  have eq : signedInput (signedInput f e.toEmbedding s) e.symm.toEmbedding
      (fun i => s (e.symm i)) = f := by
    funext x
    unfold signedInput
    congr 1
    funext i
    simp [sEmb,← mul_assoc,Int.units_mul_self]
  rwa [eq] at hh

lemma rel_input (f : (ι → ℤˣ) → ℤˣ) (e : ι ↪ κ) (s : ι → ℤˣ) :
    relSet (signedInput f e s) = (relSet f).map e := by
  rw [← rel_toReal, ← rel_toReal f]
  exact rel_comp_sEmb e s (toReal f)

lemma max_input (hf : IsMax m f) (e : ι ↪ κ) (s : ι → ℤˣ) :
    IsMax m (signedInput f e s) := by
  refine ⟨?_,by rw [rel_input,card_map,hf.2]⟩
  let φ := toReal f
  have hexp (x : κ → ℤˣ) : toReal (signedInput f e s) x =
      ∑ S : Finset ι, fourier φ S * (chi S s * chi (S.map e) x) := by
    change φ (sEmb e s x) = _
    rw [fourier_expansion φ]
    simp_rw [chi_sEmb]
  refine DegLE.congr ?_ (fun x => (hexp x).symm)
  refine DegLE.sum fun S _ => ?_
  by_cases h : fourier φ S = 0
  · exact (degLE_zero_fun _).congr fun x => by rw [h];ring
  have hs : S.card ≤ m := le_of_not_gt (fun hl => h (hf.1 S hl))
  exact (((degLE_chi (S.map e)).mono (by rw [card_map];exact hs)).const_mul _).const_mul _

omit [Fintype ι] [Fintype κ] in
lemma side_input (f : (ι → ℤˣ) → ℤˣ) (e : ι ↪ κ) (s : ι → ℤˣ)
    (a b : ι) (q : ℤˣ) :
    onSide (e a) (e b) q (signedInput f e s) =
      signedInput (onSide a b (s a * s b * q) f) e s := by
  funext x
  unfold onSide signedInput
  congr 1
  funext i
  by_cases he : i = a
  · subst i
    simp only [sEmb,Function.update_self]
    rw [show s a * s b * q * (s b * x (e b)) =
      s a * (s b * s b) * (q * x (e b)) by ac_rfl,Int.units_mul_self,mul_one]
  · simp only [sEmb,Function.update_of_ne he,Function.update_of_ne (e.injective.ne he)]

lemma only_input (f : (ι → ℤˣ) → ℤˣ) (e : ι ↪ κ) (s : ι → ℤˣ)
    (a b : ι) (q : ℤˣ) :
    onlyOn (signedInput f e s) (e a) (e b) q =
      (onlyOn f a b (s a * s b * q)).map e := by
  unfold onlyOn
  rw [side_input,side_input,rel_input,rel_input,mul_neg,Finset.map_sdiff,Finset.map_sdiff,Finset.map_insert,Finset.map_singleton]

noncomputable def freshMap (e : ι ↪ κ) {X : Finset ι} {Y : Finset κ}
    (h : Y = X.map e) : ↥X ↪ ↥Y :=
  ⟨fun i => ⟨e i,by rw [h]; exact mem_map.mpr ⟨i,i.property,rfl⟩⟩,
    fun i j he => Subtype.ext (e.injective (congrArg Subtype.val he))⟩

lemma doubled_input (f : (ι → ℤˣ) → ℤˣ) (e : ι ↪ κ) (s : ι → ℤˣ)
    (a b : ι) (q : ℤˣ) {X : Finset ι} {Y : Finset κ} (h : Y = X.map e)
    (hg : CanonicalOn (dbl a b (s a * s b * q) X f) m) :
    CanonicalOn (dbl (e a) (e b) q Y (signedInput f e s)) m := by
  let p : (ι ⊕ ↥X) ↪ (κ ⊕ ↥Y) := Function.Embedding.sumMap e (freshMap e h)
  let r : (ι ⊕ ↥X) → ℤˣ := Sum.elim s (fun j => s j)
  have he : dbl (e a) (e b) q Y (signedInput f e s) =
      signedInput (dbl a b (s a * s b * q) X f) p r := by
    funext x
    have hp : sEmb p r x (.inl a) * sEmb p r x (.inl b) =
        s a * s b * (x (.inl (e a)) * x (.inl (e b))) := sEmb_mul p r x (.inl a) (.inl b)
    unfold signedInput dbl
    simp only [hp,mul_right_inj]
    split
    · rfl
    · congr 1
      funext i
      by_cases hi : i ∈ X
      · have hy : e i ∈ Y := by rw [h];exact mem_map.mpr ⟨i,hi,rfl⟩
        simp only [sEmb,otherPt,dite_eq_left hi,dite_eq_left hy]
        rfl
      · have hy : e i ∉ Y := by rw [h];simpa using hi
        simp only [sEmb,otherPt,dite_eq_right hi,dite_eq_right hy,e.injective.eq_iff]
        by_cases ha : i = a
        · subst i
          simp only [ite_true,mul_neg]
          rfl
        · simp only [ite_eq_right ha]
          rfl
  rw [he]
  exact canon_input hg p r

theorem inverse_of_classification (hc : Classification4C m)
    (ih : ∀ j, 1 ≤ j → j < m → UniqueAt j) : InverseAt m := by
  intro I instF instD F hf A B hab q hn hg
  let e := Fintype.equivFin I
  let p := e.toEmbedding
  let r : I → ℤˣ := fun i => if i = A then q else 1
  have hr : r A * r B * 1 = q := by simp [r,hab.symm]
  have hs := only_input F p r A B 1
  rw [hr] at hs
  have hm := max_input hf p r
  have hne : (onlyOn (signedInput F p r) (p A) (p B) 1).Nonempty := by
    rw [hs]
    exact hn.map
  have hd := doubled_input (m := m) F p r A B 1 hs (by rw [hr];exact hg)
  exact canon_back e r (positive_inverse_of_classification hc ih hm (p.injective.ne hab) hne hd)

end MaximalRelevantVariables.Uniqueness
open MaximalRelevantVariables.Uniqueness
#print axioms inverse_of_classification

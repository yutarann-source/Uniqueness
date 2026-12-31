module
public import FullParity
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical

abbrev BoundedCube (d n : ℕ) := {f : BooleanFunction n // DegLE (toReal f) d}
abbrev FullCube (d n : ℕ) := {f : BoundedCube d n // relSet f.val = univ}
def countB (d n : ℕ) := Fintype.card (BoundedCube d n)
def countA (d n : ℕ) := Fintype.card (FullCube d n)

variable {n d : ℕ}
def labelEmb (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

lemma label_range (S : Finset (Fin n)) : univ.map (labelEmb S) = S := by
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (S.equivFin.symm j).property
  · intro hi
    refine ⟨S.equivFin ⟨i,hi⟩,mem_univ _,?_⟩
    change (S.equivFin.symm (S.equivFin ⟨i,hi⟩)).val = i
    simp

def liftCube (S : Finset (Fin n)) (f : BooleanFunction S.card) : BooleanFunction n :=
  fun x => f (fun i => x (labelEmb S i))

lemma lift_rel (S : Finset (Fin n)) (f : BooleanFunction S.card) :
    relSet (liftCube S f) = (relSet f).map (labelEmb S) := by
  have hh := rel_comp_sEmb (labelEmb S) (fun _ => 1) (toReal f)
  rw [rel_toReal] at hh
  rw [← hh,← rel_toReal]
  congr 1
  funext x
  apply congrArg sgn
  apply congrArg f
  funext i
  simp [sEmb]

def liftFull (S : Finset (Fin n)) (f : FullCube d S.card) :
    {g : BoundedCube d n // relSet g.val = S} :=
  ⟨⟨liftCube S f.val.val, f.val.property.comp_embedding (labelEmb S)⟩,
    (lift_rel S f.val.val).trans (by rw [f.property,label_range])⟩

theorem lift_bijective (S : Finset (Fin n)) : Function.Bijective (liftFull (d := d) S) := by
  let e := labelEmb S
  let ext := fun y : Fin S.card → ℤˣ => Function.extend e y (fun _ => 1)
  have he (y : Fin S.card → ℤˣ) (i : Fin S.card) : ext y (e i) = y i :=
    e.injective.extend_apply _ _ _
  constructor
  · intro f g h
    apply Subtype.ext
    apply Subtype.ext
    funext y
    have hh : f.val.val (fun i => ext y (e i)) = g.val.val (fun i => ext y (e i)) :=
      congrArg (fun z => z.val.val (ext y)) h
    simpa only [he] using hh
  · intro g
    let f : BooleanFunction S.card := fun y => g.val.val (ext y)
    have hf : liftCube S f = g.val.val := by
      funext x
      apply apply_eq_of_disjoint_relSet (g := g.val.val) (D := Sᶜ) (by rw [g.property]; exact disjoint_compl_left)
      intro i hi
      have hi' : i ∈ S := by simpa using hi
      rw [← label_range S] at hi'
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi'
      exact he (fun i => x (e i)) j
    have hdeg : DegLE (toReal f) d := by
      intro T hT
      rw [← Lemma9.fourier_pull_map e e.injective]
      change fourier (toReal (liftCube S f)) (T.map e) = 0
      rw [hf]
      exact g.val.property _ (by simpa using hT)
    have hrel : relSet f = univ := by
      apply map_injective (labelEmb S)
      rw [← lift_rel,hf,g.property,label_range]
    exact ⟨⟨⟨f,hdeg⟩,hrel⟩,Subtype.ext (Subtype.ext hf)⟩

theorem count_support (d n : ℕ) :
    countB d n = ∑ j ∈ range (n+1), n.choose j * countA d j := by
  let p := fun f : BoundedCube d n => relSet f.val
  unfold countB
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p),Fintype.card_sigma]
  calc
    _ = ∑ S ∈ (univ : Finset (Fin n)).powerset, countA d S.card := by
      rw [powerset_univ]
      apply sum_congr rfl
      intro S _
      exact (Fintype.card_congr (Equiv.ofBijective _ (lift_bijective (d := d) S))).symm
    _ = _ := by rw [sum_powerset_apply_card (countA d)]; simp

lemma countA_zero {j : ℕ} (hj : R d < j) : countA d j = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun f => ?_⟩
  have h := card_relSet_le_R f.val.val f.val.property
  rw [f.property,card_univ,Fintype.card_fin] at h
  exact hj.not_ge h

theorem exact_count (d n : ℕ) :
    countB d n = ∑ j ∈ range (R d+1), countA d j * n.choose j := by
  rw [count_support]
  simp_rw [mul_comm (n.choose _)]
  apply sum_congr_of_eq_on_inter
  · intro j _ hj
    rw [countA_zero (by simp at hj; omega),zero_mul]
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega),mul_zero]
  · intros; rfl

end MaximalRelevantVariables.Uniqueness
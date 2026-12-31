module
public import RootSets
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {n k d : ℕ} {a b : Fin n} {S : Finset (Fin n)}

lemma size_succ (k : ℕ) : R (k+2) = 2*R (k+1)+2 := by
  have h := exact_size (k+1) (by omega)
  have h' := exact_size (k+2) (by omega)
  rw [Nat.add_sub_cancel] at h
  rw [show k+2-1=k+1 by omega,pow_succ] at h'
  omega

lemma canon_size {f : BooleanFunction n} (h : Canonical f d) (hd : 1 ≤ d) :
    (relSet f).card = R d := by
  have hc := h.count
  rw [relevantSet_eq_relSet] at hc
  have := exact_size d hd
  omega

lemma bounded_canon (f : BoundedCube d n) (hd : 1 ≤ d) (h : (relSet f.val).card = R d) :
    Canonical f.val d := by
  apply uniqueness d hd f.val ((degree_le_iff _ _).mpr f.property)
  rw [relevantSet_eq_relSet,h]
  have := exact_size d hd
  omega

abbrev Fixed (d : ℕ) (S : Finset (Fin n)) := {f : BoundedCube d n // relSet f.val = S}

lemma fixed_count (d : ℕ) (S : Finset (Fin n)) :
    Fintype.card (Fixed d S) = countA d S.card :=
  (Fintype.card_congr (Equiv.ofBijective _ (lift_bijective (d := d) S))).symm

lemma ForkAt.decode {T U V : BooleanFunction n} {s : ℤˣ}
    (h : ForkAt T U V a b s) (x : Cube n) :
    U x = T (Function.update (Function.update x a 1) b s) := by
  let y := Function.update (Function.update x a 1) b s
  have hy : U y = U x := by
    apply apply_eq_of_disjoint_relSet (D := {a,b})
    · have ha := h.freshA
      have hb := h.freshB
      simp only [mem_union] at ha hb
      rw [disjoint_left]
      simp only [mem_insert,mem_singleton]
      grind
    · intro i hi
      simp at hi
      simp [y,Function.update_of_ne hi.1,Function.update_of_ne hi.2]
  change U x = T y
  rw [h.eval,hy]
  simp [y,Function.update_of_ne h.distinct,Int.units_mul_self]

abbrev Rooted (k : ℕ) (a b : Fin n) :=
  {f : FullCube (k+2) n // HasRoot k f.val.val {a,b}}

def leftSide (k : ℕ) (a b : Fin n) (f : Rooted k a b) := onlyOn f.val.val.val a b 1

abbrev Slice (k : ℕ) (a b : Fin n) (S : Finset (Fin n)) :=
  {f : Rooted k a b // leftSide k a b f = S}

lemma slice_data (hab : a ≠ b) (f : Rooted k a b) :
    ∃ U V, ForkAt f.val.val.val U V a b 1 ∧
      Canonical U (k+1) ∧ Canonical V (k+1) ∧
      relSet U = leftSide k a b f ∧ relSet V = ({a,b} : Finset _)ᶜ \ leftSide k a b f := by
  obtain ⟨U,V,hu,hv,p⟩ := f.property.orient hab
  have he : relSet U = leftSide k a b f := p.root_sets.symm
  refine ⟨U,V,p,hu,hv,he,?_⟩
  rw [← he]
  have hf := f.val.property
  change relSet f.val.val.val = univ at hf
  rw [p.support] at hf
  have ha := p.freshA
  have hb := p.freshB
  have hd := disjoint_left.mp p.disjoint
  ext i
  have hi : i ∈ ({a,b} : Finset _) ∪ (relSet U ∪ relSet V) := by rw [hf];simp
  simp only [mem_sdiff,mem_compl,mem_insert,mem_singleton,mem_union] at *
  grind

lemma slice_mem (hab : a ≠ b) (f : Rooted k a b) :
    leftSide k a b f ∈ powersetCard (R (k+1)) ({a,b} : Finset _)ᶜ := by
  obtain ⟨U,V,p,hu,_,he,_⟩ := slice_data hab f
  rw [← he,mem_powersetCard]
  refine ⟨?_,canon_size hu (by omega)⟩
  intro i hi
  have ha := p.freshA
  have hb := p.freshB
  simp only [mem_compl,mem_insert,mem_singleton,mem_union] at *
  grind

lemma decodeSlice (hab : a ≠ b) (f : Slice k a b S) :
    ∃ uv : Fixed (k+1) S × Fixed (k+1) (({a,b} : Finset _)ᶜ \ S),
      ForkAt f.val.val.val.val uv.1.val.val uv.2.val.val a b 1 := by
  classical
  choose U V h using (fun g : Rooted k a b => slice_data hab g)
  obtain ⟨hf,hu,hv,he,hv'⟩ := h f.val
  exact ⟨(⟨⟨U f.val,(degree_le_iff _ _).mp (hu.exact_degree (by omega)).le⟩,he.trans f.property⟩,
    ⟨⟨V f.val,(degree_le_iff _ _).mp (hv.exact_degree (by omega)).le⟩,by rw [hv',f.property]⟩),hf⟩

theorem slice_count (hn : n = R (k+2)) (hab : a ≠ b)
    (hs : S ∈ powersetCard (R (k+1)) ({a,b} : Finset _)ᶜ) :
    Fintype.card (Slice k a b S) = (countA (k+1) (R (k+1)))^2 := by
  obtain ⟨sub,hs⟩ := mem_powersetCard.mp hs
  have ht : (({a,b} : Finset _)ᶜ \ S).card = R (k+1) := by
    rw [card_sdiff_of_subset sub,card_compl,Fintype.card_fin,card_pair hab,hs,hn,size_succ]
    omega
  choose D hD using (fun f : Slice k a b S => decodeSlice hab f)
  have bij : Function.Bijective D := by
    constructor
    · intro f g h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact ((hD f).eval x).trans (by rw [h]; exact ((hD g).eval x).symm)
    · rintro ⟨u,v⟩
      have hu := bounded_canon u.val (by omega) (by rw [u.property,hs])
      have hv := bounded_canon v.val (by omega) (by rw [v.property,ht])
      have he : relSet u.val.val ∪ relSet v.val.val = ({a,b} : Finset _)ᶜ := by
        rw [u.property,v.property,union_sdiff_of_subset sub]
      have hd : Disjoint (relSet u.val.val) (relSet v.val.val) := by
        rw [u.property,v.property]
        exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
      have ha : a ∉ relSet u.val.val ∪ relSet v.val.val := by rw [he];simp
      have hb : b ∉ relSet u.val.val ∪ relSet v.val.val := by rw [he];simp
      let T : BooleanFunction n := fun x => if x a = x b then x a * u.val.val x else x a * v.val.val x
      have ht' : Canonical T (k+2) := graft hu hv hd hab ha hb
      have hfull : relSet T = univ := eq_univ_of_card _
        (by rw [canon_size ht' (by omega),Fintype.card_fin,hn])
      have p : ForkAt T u.val.val v.val.val a b 1 :=
        ⟨hab,ha,hb,hd,by rw [he,hfull,union_compl],fun x => by simp [T]⟩
      let f : FullCube (k+2) n :=
        ⟨⟨T,(degree_le_iff _ _).mp (ht'.exact_degree (by omega)).le⟩,hfull⟩
      let z : Slice k a b S := ⟨⟨f,⟨a,b,_,_,rfl,hu,hv,p⟩⟩,p.root_sets.trans u.property⟩
      refine ⟨z,Prod.ext ?_ ?_⟩
      · apply Subtype.ext
        apply Subtype.ext
        funext x
        exact ((hD z).decode x).trans (p.decode x).symm
      · apply Subtype.ext
        apply Subtype.ext
        funext x
        exact ((hD z).swap.decode x).trans (p.swap.decode x).symm
  rw [Fintype.card_congr (Equiv.ofBijective D bij),Fintype.card_prod,
    fixed_count,fixed_count,hs,ht,sq]

theorem rooted_count (hn : n = R (k+2)) (hab : a ≠ b) :
    Fintype.card (Rooted k a b) =
      (2*R (k+1)).choose (R (k+1)) * (countA (k+1) (R (k+1)))^2 := by
  let W := powersetCard (R (k+1)) ({a,b} : Finset _)ᶜ
  have hw : W.card = (2*R (k+1)).choose (R (k+1)) := by
    unfold W
    rw [card_powersetCard,card_compl,Fintype.card_fin,card_pair hab,hn,size_succ]
    simp
  have he := sum_fiberwise_of_maps_to (s := univ) (t := W) (g := leftSide k a b)
    (fun f _ => slice_mem hab f) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Nat.cast_id] at he
  rw [← he,← hw,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro S hs
  simpa only [Slice,Fintype.card_subtype] using slice_count hn hab hs

end MaximalRelevantVariables.Uniqueness

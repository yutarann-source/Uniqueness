module
public import SmallCounts
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {n k : ℕ} {T U V : BooleanFunction n} {a b : Fin n}

def HasRoot (k : ℕ) (T : BooleanFunction n) (A : Finset (Fin n)) : Prop :=
  ∃ a b U V, A = {a,b} ∧ Canonical U (k+1) ∧ Canonical V (k+1) ∧ ForkAt T U V a b 1

lemma HasRoot.pair {A : Finset (Fin n)} (h : HasRoot k T A) : A.card = 2 := by
  obtain ⟨_,_,_,_,rfl,_,_,hh⟩ := h
  exact card_pair hh.distinct

lemma HasRoot.orient (h : HasRoot k T {a,b}) (hab : a ≠ b) :
    ∃ U V, Canonical U (k+1) ∧ Canonical V (k+1) ∧ ForkAt T U V a b 1 := by
  obtain ⟨c,d,u,v,he,hu,hv,hf⟩ := h
  rcases pair_order hab hf.distinct (by rw [he];simp) (by rw [he];simp) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,v,hu,hv,hf⟩
  · exact ⟨u,_,hu,hv.neg,hf.reverse⟩

lemma ForkAt.other_root {c d w : Fin n} {q : ℤˣ}
    (h : ForkAt T U V a b 1) (hu : Canonical U (k+1)) (hv : Canonical V (k+1))
    (hf : relSet T = univ) (hcd : c ≠ d) (hw : w = a ∨ w = b) (hl : Locked T w c d q) :
    k = 0 ∧ ({c,d} : Finset (Fin n)) = ({a,b} : Finset (Fin n))ᶜ := by
  obtain ⟨r,eq⟩ := h.selector_lock hw hl
  have rev (x : Cube n) (hx : x c ≠ q * x d) : V x = r * U x := by
    rw [eq x hx,← mul_assoc,Int.units_mul_self,one_mul]
  have sub := confined hcd h.disjoint eq (can_nonempty hv)
  have sub' := confined hcd h.disjoint.symm rev (can_nonempty hu)
  have small := card_le_card sub
  have he := hu.count
  rw [relevantSet_eq_relSet] at he
  rw [card_pair hcd,he] at small
  have hk : k = 0 := by
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel,pow_succ] at small
      have hp : 0 < (2:ℕ)^k := by positivity
      omega
  have su : relSet U ∪ relSet V = ({c,d} : Finset _) := by
    apply eq_of_subset_of_card_le (union_subset sub sub')
    rw [card_pair hcd,card_union_of_disjoint h.disjoint]
    have := card_pos.mpr (can_nonempty hu)
    have := card_pos.mpr (can_nonempty hv)
    omega
  refine ⟨hk,?_⟩
  rw [← su]
  rw [h.support] at hf
  have ha := h.freshA
  have hb := h.freshB
  ext i
  have hi : i ∈ ({a,b} : Finset _) ∪ (relSet U ∪ relSet V) := by rw [hf];simp
  simp only [mem_union,mem_insert,mem_singleton,mem_compl] at *
  grind

lemma root_alternative {A B : Finset (Fin n)} (hf : relSet T = univ)
    (h : HasRoot k T A) (h' : HasRoot k T B) :
    B = A ∨ (k = 0 ∧ B = Aᶜ) := by
  obtain ⟨a,b,u,v,rfl,hu,hv,p⟩ := h
  obtain ⟨c,d,l,r,rfl,_,_,p'⟩ := h'
  by_cases he : ({c,d} : Finset _) = {a,b}
  · exact .inl he
  right
  have hn : ¬ ({a,b} : Finset _) ⊆ {c,d} := fun sub =>
    he (eq_of_subset_of_card_le sub (by rw [card_pair p.distinct,card_pair p'.distinct])).symm
  obtain ⟨w,hw,hout⟩ := not_subset.mp hn
  have ht : w ∈ relSet T := by rw [hf]; simp
  rw [p'.support] at ht
  have hmem := (mem_union.mp ht).resolve_left hout
  simp only [mem_insert,mem_singleton] at hw
  rcases mem_union.mp hmem with hl|hr
  · rw [← p'.root_sets] at hl
    exact p.other_root hu hv hf p'.distinct hw ((exclusive_iff p'.distinct).mp hl).2.2.2
  · rw [← p'.swap.root_sets] at hr
    exact p.other_root hu hv hf p'.distinct hw ((exclusive_iff p'.distinct).mp hr).2.2.2

lemma root_rotate_two {A : Finset (Fin n)} (hf : relSet T = univ) (h : HasRoot 0 T A) :
    HasRoot 0 T Aᶜ := by
  obtain ⟨a,b,u,v,rfl,hu,hv,p⟩ := h
  obtain ⟨i,r,rfl⟩ := one_dict hu
  obtain ⟨j,s,rfl⟩ := one_dict hv
  obtain ⟨l,w,hl,hw,q⟩ := rotate18 p
  have h' : HasRoot 0 T {i,j} := ⟨i,j,l,w,rfl,hl,hw,q⟩
  rcases root_alternative hf (A := {a,b}) ⟨a,b,_,_,rfl,hu,hv,p⟩ h' with he | ⟨_,he⟩
  · have hi : a ∈ ({i,j} : Finset _) := by rw [he];simp
    apply False.elim
    apply p.freshA
    simpa [(dict_data i r).2,(dict_data j s).2] using hi
  · rwa [← he]

theorem root_count (hc : Canonical T (k+2)) (hf : relSet T = univ) :
    (univ.filter (HasRoot k T)).card = if k = 0 then 2 else 1 := by
  obtain ⟨a,b,u,v,hu,hv,p⟩ := canonical_positive_fork hc
  let A : Finset (Fin n) := {a,b}
  have h : HasRoot k T A := ⟨a,b,u,v,rfl,hu,hv,p⟩
  by_cases hk : k = 0
  · subst k
    have ne : A ≠ Aᶜ := by
      intro e
      have ha : a ∈ A := by simp [A]
      exact (mem_compl.mp (e ▸ ha : a ∈ Aᶜ)) ha
    have eq : univ.filter (HasRoot 0 T) = {A,Aᶜ} := by
      ext B
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro hh
        exact (root_alternative hf h hh).imp_right And.right
      · rintro (rfl|rfl)
        · exact h
        · exact root_rotate_two hf h
    rw [eq,card_pair ne,ite_eq_left rfl]
  · have eq : univ.filter (HasRoot k T) = {A} := by
      ext B
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hh => (root_alternative hf h hh).resolve_right (fun e => hk e.1),
        fun e => e.symm ▸ h⟩
    rw [eq,card_singleton,ite_eq_right hk]

end MaximalRelevantVariables.Uniqueness

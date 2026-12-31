module
public import BoxCover
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness.BoxCover
open Finset
open scoped Classical
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {k : ℕ}

abbrev Side (P : BoxCover ι J (k+1)) (i : ι) (s : ℤˣ) := {j : J // P.value j i = s}

def branch (P : BoxCover ι J (k+1)) (i : ι) (hi : ∀ j, i ∈ P.fixed j) (s : ℤˣ) :
    BoxCover ι (P.Side i s) k where
  fixed j := (P.fixed j.val).erase i
  value j := P.value j.val
  size j := by rw [card_erase_of_mem (hi _),P.size,Nat.add_sub_cancel]
  partition x := by
    obtain ⟨j,hj,hu⟩ := P.partition (Function.update x i s)
    have hji : P.value j i = s := by simpa using (hj i (hi j)).symm
    refine ⟨⟨j,hji⟩,?_,?_⟩
    · intro a ha
      obtain ⟨hne,h⟩ := mem_erase.mp ha
      simpa [Function.update_of_ne hne] using hj a h
    · intro u h
      apply Subtype.ext
      apply hu
      intro a ha
      by_cases e : a = i
      · subst a
        exact (Function.update_self _ _ _).trans u.property.symm
      rw [Function.update_of_ne e]
      exact h a (mem_erase.mpr ⟨e,ha⟩)

omit [Fintype ι] in
lemma branch_used (P : BoxCover ι J (k+1)) (i : ι) (hi : ∀ j, i ∈ P.fixed j) (s : ℤˣ) (a : ι) :
    a ∈ (P.branch i hi s).used ↔ a ≠ i ∧ ∃ j, P.value j i = s ∧ a ∈ P.fixed j := by
  rw [mem_used]
  constructor
  · rintro ⟨⟨j,hj⟩,ha⟩
    obtain ⟨hn,hm⟩ := mem_erase.mp ha
    exact ⟨hn,j,hj,hm⟩
  · rintro ⟨hn,j,hj,hm⟩
    exact ⟨⟨j,hj⟩,mem_erase.mpr ⟨hn,hm⟩⟩

lemma branches_tight (P : BoxCover ι J (k+1)) (i : ι) (hi : ∀ j, i ∈ P.fixed j)
    (ht : P.used.card + 1 = 2^(k+1)) :
    let A := (P.branch i hi 1).used
    let B := (P.branch i hi (-1)).used
    A.card + 1 = 2^k ∧ B.card + 1 = 2^k ∧ Disjoint A B ∧ P.used = insert i (A ∪ B) := by
  let A := (P.branch i hi 1).used
  let B := (P.branch i hi (-1)).used
  have he : P.used = insert i (A ∪ B) := by
    ext a
    unfold A B
    rw [P.mem_used,mem_insert,mem_union,branch_used,branch_used]
    constructor
    · rintro ⟨j,hj⟩
      by_cases h : a = i
      · exact .inl h
      rcases Int.units_eq_one_or (P.value j i) with e|e
      · exact .inr (.inl ⟨h,j,e,hj⟩)
      · exact .inr (.inr ⟨h,j,e,hj⟩)
    · rintro (rfl|⟨_,j,_,hj⟩|⟨_,j,_,hj⟩)
      · obtain ⟨j,_⟩ := P.partition (fun _ => 1)
        exact ⟨j,hi j⟩
      · exact ⟨j,hj⟩
      · exact ⟨j,hj⟩
  have hn : i ∉ A ∪ B := by simp [A,B,branch_used]
  rw [he,card_insert_of_notMem hn,pow_succ] at ht
  have ha : A.card + 1 ≤ 2^k := (P.branch i hi 1).dimension
  have hb : B.card + 1 ≤ 2^k := (P.branch i hi (-1)).dimension
  have hu := card_union_le A B
  exact ⟨by change A.card+1 = _;omega,by change B.card+1 = _;omega,
    card_union_eq_card_add_card.mp (show (A ∪ B).card = A.card + B.card by omega),he⟩

/-- Each recursive call uses the original row labels restricted to the physical side.
Only the used coordinates are counted. The ambient cube retains unused inputs. -/
def Perfect : (k : ℕ) → {J : Type} → [Fintype J] → BoxCover ι J k → Prop
  | 0, J, _, P => Fintype.card J = 1 ∧ P.used = ∅
  | k+1, _, _, P =>
    ∃ (i : ι) (hi : ∀ j, i ∈ P.fixed j),
      let L := P.branch i hi 1
      let R := P.branch i hi (-1)
      Fintype.card (P.Side i 1) = 2^k ∧ Fintype.card (P.Side i (-1)) = 2^k ∧
      L.used.card+1 = 2^k ∧ R.used.card+1 = 2^k ∧ Disjoint L.used R.used ∧
      P.used = insert i (L.used ∪ R.used) ∧ Perfect k L ∧ Perfect k R

theorem recursive_partition (P : BoxCover ι J k) (ht : P.used.card+1 = 2^k) : Perfect k P := by
  induction k generalizing J with
  | zero =>
    rw [Perfect]
    exact ⟨by simpa using P.rows,card_eq_zero.mp (by simpa using ht)⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := P.common (by omega) ht
    obtain ⟨ha,hb,hd,he⟩ := P.branches_tight i hi ht
    rw [Perfect]
    exact ⟨i,hi,(P.branch i hi 1).rows,(P.branch i hi (-1)).rows,ha,hb,hd,he,
      ih _ ha,ih _ hb⟩

end MaximalRelevantVariables.Uniqueness.BoxCover

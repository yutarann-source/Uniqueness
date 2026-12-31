module
public import MaximalRelevantVariables.PathCell
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {n k t : ℕ} {T U V : BooleanFunction n} {a b c d w : Fin n} {s q : ℤˣ}

def Locked (T : BooleanFunction n) (w a b : Fin n) (q : ℤˣ) : Prop :=
  ∀ x, T (flip w x) ≠ T x → x a = q * x b

lemma exclusive_iff (hab : a ≠ b) :
    w ∈ onlyOn T a b q ↔ w ∈ relSet T ∧ w ≠ a ∧ w ≠ b ∧ Locked T w a b q := by
  constructor
  · intro h
    have ha : w ≠ a := fun e => notMem_onlyOn_left T a b q (e ▸ h)
    have hb : w ≠ b := fun e => notMem_onlyOn_right T a b q (e ▸ h)
    obtain ⟨y,_,hy⟩ := (isRel_onSide_iff T hab q ha hb).mp
      (mem_relSet.mp (onlyOn_subset T a b q h))
    refine ⟨mem_relSet.mpr ⟨y,hy⟩,ha,hb,fun x hx => ?_⟩
    by_contra hn
    have he := Int.units_ne_iff_eq_neg.mp (mt units_mul_eq_iff_eq_mul.mp hn)
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_relSet.mpr
      ((isRel_onSide_iff T hab (-q) ha hb).mpr ⟨x,he,hx⟩))
  · rintro ⟨hr,ha,hb,hl⟩
    obtain ⟨x,hx⟩ := mem_relSet.mp hr
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_relSet.mpr
      ((isRel_onSide_iff T hab q ha hb).mpr ⟨x,units_mul_eq_iff_eq_mul.mpr (hl x hx),hx⟩),?_⟩,
      by simp [ha,hb]⟩
    intro hn
    obtain ⟨y,hy,hz⟩ := (isRel_onSide_iff T hab (-q) ha hb).mp (mem_relSet.mp hn)
    exact units_ne_neg_self q ((units_mul_eq_iff_eq_mul.mpr (hl y hz)).symm.trans hy)

lemma locked_mem (hw : w ∈ relSet T) (ha : w ≠ a) (hl : Locked T w a b q)
    (hab : a ≠ b) : a ∈ relSet T := by
  by_contra hn
  obtain ⟨x,hx⟩ := mem_relSet.mp hw
  have inv (y : Cube n) : T (flip a y) = T y := by
    by_contra h
    exact hn (mem_relSet.mpr ⟨y,h⟩)
  have hc : flip w (flip a x) = flip a (flip w x) := by
    funext j
    by_cases hj : j = a
    · subst j; simp [flip,ha,ha.symm]
    by_cases he : j = w
    · subst j; simp [flip,ha,ha.symm]
    simp [flip,hj,he]
  have h := hl (flip a x) (by rw [hc,inv,inv]; exact hx)
  simp only [flip, Function.update_self, Function.update_of_ne hab.symm] at h
  exact neg_units_ne_self _ (h.trans (hl x hx).symm)

lemma locked_symm (hl : Locked T w a b q) : Locked T w b a q := by
  intro x hx
  rw [hl x hx, ← mul_assoc, Int.units_mul_self, one_mul]

lemma exclusive_pair (hab : a ≠ b) (h : (onlyOn T a b q).Nonempty) :
    a ∈ relSet T ∧ b ∈ relSet T := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨hr,ha,hb,hl⟩ := (exclusive_iff hab).mp hi
  exact ⟨locked_mem hr ha hl hab, locked_mem hr hb (locked_symm hl) hab.symm⟩

lemma unchanged (hn : w ∉ relSet T) (x : Cube n) : T (flip w x) = T x := by
  by_contra he
  exact hn (mem_relSet.mpr ⟨x,he⟩)

lemma ForkAt.child_change (h : ForkAt T U V c d s) (hw : w ∈ relSet U) (x : Cube n) :
    T (flip w x) ≠ T x ↔ x c = s * x d ∧ U (flip w x) ≠ U x := by
  have hc : c ≠ w := fun e => h.freshA (mem_union_left _ (e.symm ▸ hw))
  have hd : d ≠ w := fun e => h.freshB (mem_union_left _ (e.symm ▸ hw))
  have hv := unchanged (disjoint_left.mp h.disjoint hw) x
  have fc : flip w x c = x c := Function.update_of_ne hc _ _
  have fd : flip w x d = x d := Function.update_of_ne hd _ _
  rw [h.eval, h.eval x, fc,fd,hv]
  by_cases he : x c = s * x d <;> simp [he]

lemma ForkAt.child_lock (h : ForkAt T U V c d s) (hw : w ∈ relSet U)
    (free : (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b)) :
    Locked T w a b q ↔ Locked U w a b q := by
  constructor
  · intro hl x hx
    by_cases he : x c = s * x d
    · exact hl x ((h.child_change hw x).mpr ⟨he,hx⟩)
    have act (j : Fin n) (hj : j ∉ relSet U) (ha : j ≠ a) (hb : j ≠ b)
        (hp : flip j x c = s * flip j x d) : x a = q * x b := by
      have hwj : w ≠ j := by rintro rfl; contradiction
      have hc : flip w (flip j x) = flip j (flip w x) := by
        funext i
        by_cases hi : i = j
        · subst i; simp [flip,hwj,hwj.symm]
        by_cases hi' : i = w
        · subst i; simp [flip,hwj,hwj.symm]
        simp [flip,hi,hi']
      have hy := hl (flip j x) ((h.child_change hw _).mpr
        ⟨hp,by rw [hc,unchanged hj,unchanged hj];exact hx⟩)
      simpa only [flip,Function.update_of_ne ha.symm,Function.update_of_ne hb.symm] using hy
    have hn := Int.units_ne_iff_eq_neg.mp he
    rcases free with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply act c (fun e => h.freshA (mem_union_left _ e)) ha hb
      simp [flip,h.distinct.symm,hn]
    · apply act d (fun e => h.freshB (mem_union_left _ e)) ha hb
      simp [flip,h.distinct,hn]
  · exact fun hl x hx => hl x ((h.child_change hw x).mp hx).2

lemma ForkAt.selector_lock (h : ForkAt T U V c d s) (hw : w = c ∨ w = d)
    (hl : Locked T w a b q) :
    ∃ r : ℤˣ, ∀ x : Cube n, x a ≠ q * x b → U x = r * V x := by
  have hc : c ∉ relSet U := fun e => h.freshA (mem_union_left _ e)
  have hc' : c ∉ relSet V := fun e => h.freshA (mem_union_right _ e)
  have hd : d ∉ relSet U := fun e => h.freshB (mem_union_left _ e)
  have hd' : d ∉ relSet V := fun e => h.freshB (mem_union_right _ e)
  have eq (x : Cube n) (hx : x a ≠ q * x b) : T (flip w x) = T x :=
    Classical.byContradiction fun he => hx (hl x he)
  rcases hw with rfl | rfl
  · refine ⟨-1,fun x hx => ?_⟩
    have e := eq x hx
    rw [h.eval,h.eval x,unchanged hc,unchanged hc'] at e
    simp only [flip,Function.update_self,Function.update_of_ne h.distinct.symm,
      neg_eq_iff_eq_neg, ← Int.units_ne_iff_eq_neg] at e
    rw [neg_one_mul]
    by_cases he : x w = s * x d
    · rw [ite_eq_right (not_not.mpr he),ite_eq_left he,neg_mul, ← mul_neg] at e
      exact (mul_left_cancel e).symm
    · rw [ite_eq_left he,ite_eq_right he,neg_mul, ← mul_neg] at e
      exact neg_eq_iff_eq_neg.mp (mul_left_cancel e)
  · refine ⟨1,fun x hx => ?_⟩
    have e := eq x hx
    rw [h.eval,h.eval x,unchanged hd,unchanged hd'] at e
    simp only [flip,Function.update_self,Function.update_of_ne h.distinct,
      mul_neg, ← Int.units_ne_iff_eq_neg] at e
    by_cases he : x c = s * x w
    · simp [he] at e
      simpa using e.symm
    · simp [he] at e
      simpa using e


lemma confine_aux (hab : a ≠ b) (hd : Disjoint (relSet U) (relSet V))
    (eq : ∀ x : Cube n, x a ≠ q * x b → U x = s * V x)
    (free : a ∉ relSet U ∨ b ∉ relSet U) : relSet U ⊆ ({a,b} : Finset _) := by
  intro i hi
  by_contra hn
  simp at hn
  have iv := disjoint_left.mp hd hi
  have E (x : Cube n) (hx : x a ≠ q * x b) : U (flip i x) = U x := by
    have hy : flip i x a ≠ q * flip i x b := by
      simpa only [flip,Function.update_of_ne (Ne.symm hn.1),Function.update_of_ne (Ne.symm hn.2)] using hx
    rw [eq _ hy,eq x hx,unchanged iv]
  have hl : Locked U i a b q := fun x hx => Classical.byContradiction fun he => hx (E x he)
  exact free.elim (fun h => h (locked_mem hi hn.1 hl hab))
    (fun h => h (locked_mem hi hn.2 (locked_symm hl) hab.symm))

lemma confined (hab : a ≠ b) (hd : Disjoint (relSet U) (relSet V))
    (eq : ∀ x : Cube n, x a ≠ q * x b → U x = s * V x)
    (hv : (relSet V).Nonempty) : relSet U ⊆ ({a,b} : Finset _) := by
  apply confine_aux hab hd eq
  by_cases ha : a ∈ relSet U
  · right
    intro hb
    have he (x : Cube n) (hx : x a ≠ q * x b) : V x = s * U x := by
      rw [eq x hx, ← mul_assoc,Int.units_mul_self,one_mul]
    obtain ⟨i,hi⟩ := hv
    have h := confine_aux hab hd.symm he (.inl (disjoint_left.mp hd ha)) hi
    simp at h
    rcases h with rfl | rfl
    · exact disjoint_left.mp hd ha hi
    · exact disjoint_left.mp hd hb hi
  · exact .inl ha

lemma can_nonempty (h : Canonical T (k+1)) : (relSet T).Nonempty := by
  have hc := h.count
  rw [relevantSet_eq_relSet] at hc
  simp only [Nat.add_sub_cancel] at hc
  have hp : 0 < (2:ℕ)^k := by positivity
  rw [← card_pos]
  omega

lemma ForkAt.lift_sets (h : ForkAt T U V c d s) (hab : a ≠ b)
    (ha : a ∈ relSet U) (hb : b ∈ relSet U) (hv : (relSet V).Nonempty) (q : ℤˣ) :
    onlyOn T a b q = onlyOn U a b q := by
  have free : c ≠ a ∧ c ≠ b := ⟨fun e => h.freshA (mem_union_left _ (e.symm ▸ ha)),
    fun e => h.freshA (mem_union_left _ (e.symm ▸ hb))⟩
  ext i
  rw [exclusive_iff hab,exclusive_iff hab]
  have sub : relSet U ⊆ relSet T := by rw [h.support];exact fun _ hi => mem_union_right _ (mem_union_left _ hi)
  constructor
  · rintro ⟨hi,hia,hib,hl⟩
    have hu : i ∈ relSet U := by
      rw [h.support,mem_union,mem_union,mem_insert,mem_singleton] at hi
      rcases hi with hw | hu | hw
      · obtain ⟨r,eq⟩ := h.selector_lock hw hl
        have rev (x : Cube n) (hx : x a ≠ q * x b) : V x = r * U x := by
          rw [eq x hx,← mul_assoc,Int.units_mul_self,one_mul]
        obtain ⟨j,hj⟩ := hv
        have hj' := confine_aux hab h.disjoint.symm rev (.inl (disjoint_left.mp h.disjoint ha)) hj
        simp at hj'
        rcases hj' with rfl | rfl
        · exact False.elim (disjoint_left.mp h.disjoint ha hj)
        · exact False.elim (disjoint_left.mp h.disjoint hb hj)
      · exact hu
      · exact False.elim (disjoint_left.mp h.disjoint ha
          (locked_mem hw hia ((h.swap.child_lock hw (.inl free)).mp hl) hab))
    exact ⟨hu,hia,hib,(h.child_lock hu (.inl free)).mp hl⟩
  · rintro ⟨hu,hia,hib,hl⟩
    exact ⟨sub hu,hia,hib,(h.child_lock hu (.inl free)).mpr hl⟩

lemma ForkAt.root_sets (h : ForkAt T U V a b s) : onlyOn T a b s = relSet U := by
  ext i
  rw [exclusive_iff h.distinct]
  constructor
  · rintro ⟨hi,ha,hb,hl⟩
    rw [h.support,mem_union,mem_union,mem_insert,mem_singleton] at hi
    rcases hi with (e|e) | hu | hv
    · contradiction
    · contradiction
    · exact hu
    · obtain ⟨x,hx⟩ := mem_relSet.mp (show i ∈ relSet T from by
        rw [h.support];exact mem_union_right _ (mem_union_right _ hv))
      have e := (h.swap.child_change hv x).mp hx
      exact False.elim (units_ne_neg_self (s * x b) (by rw [← neg_mul];exact (hl x hx).symm.trans e.1))
  · intro hu
    refine ⟨by rw [h.support];exact mem_union_right _ (mem_union_left _ hu),?_,?_,
      fun x hx => ((h.child_change hu x).mp hx).1⟩
    · rintro rfl; exact h.freshA (mem_union_left _ hu)
    · rintro rfl; exact h.freshB (mem_union_left _ hu)

def Found (T : BooleanFunction n) (a b : Fin n) (d : ℕ) :=
  ∃ k t, d = k + 2 + t ∧ Nonempty (Selected T T a b k t)

lemma found_root (h : ForkAt T U V a b 1) (hu : Canonical U (k+1)) (hv : Canonical V (k+1)) :
    Found T a b (k+2) :=
  ⟨k,0,rfl,⟨⟨T,U,V,.here,h,hu,hv,h.root_sets.symm,h.swap.root_sets.symm⟩⟩⟩

lemma found_lift (h : ForkAt T U V c d s) (hab : a ≠ b)
    (hv : Canonical V (k+1)) (hne : (onlyOn U a b 1).Nonempty)
    (hf : Found U a b (k+1)) : Found T a b (k+2) := by
  obtain ⟨ha,hb⟩ := exclusive_pair hab hne
  have he := h.lift_sets hab ha hb (can_nonempty hv)
  obtain ⟨l,t,eq,⟨v⟩⟩ := hf
  rw [eq] at hv
  exact ⟨l,t+1,by omega,⟨⟨v.P,v.U,v.V,.step h hv v.path,v.fork,v.left,v.right,
    v.plus.trans (he 1).symm,v.minus.trans (he (-1)).symm⟩⟩⟩

lemma ForkAt.reverse (h : ForkAt T U V a b 1) :
    ForkAt T U (fun x => -V x) b a 1 := by
  have hn : relSet (fun x => -V x) = relSet V := by ext i; simp [mem_relSet,IsRel]
  refine ⟨h.distinct.symm, by rw [hn]; exact h.freshB, by rw [hn]; exact h.freshA,
    by rw [hn]; exact h.disjoint, by rw [hn, pair_comm]; exact h.support, ?_⟩
  intro x
  rw [h.eval,one_mul,one_mul]
  by_cases he : x a = x b
  · simp [he]
  · rw [ite_eq_right he,ite_eq_right (Ne.symm he),Int.units_ne_iff_eq_neg.mp he,neg_mul,mul_neg]

lemma found_order (h : ForkAt T U V c d 1) (hu : Canonical U (k+1)) (hv : Canonical V (k+1))
    (p : (c = a ∧ d = b) ∨ (c = b ∧ d = a)) : Found T a b (k+2) := by
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact found_root h hu hv
  · exact found_root h.reverse hu hv.neg

def dict (a : Fin n) (r : ℤˣ) : BooleanFunction n := fun x => r * x a

lemma dict_data (a : Fin n) (r : ℤˣ) : Canonical (dict a r) 1 ∧ relSet (dict a r) = {a} := by
  let e : (tree 0).Index ↪ Fin n := ⟨fun _ => a,fun i j _ => by
    change Unit at i j; cases i; cases j; rfl⟩
  have he (x : Cube n) : dict a r x = (tree 0).eval (fun i => r * x (e i)) := rfl
  refine ⟨⟨e,fun _ => r,he⟩, (signed_support (k := 0) _ e (fun _ => r) he).trans ?_⟩
  ext i
  rw [mem_map,mem_singleton]
  constructor
  · rintro ⟨j,_,rfl⟩; rfl
  · rintro rfl; exact ⟨(show (tree 0).Index from ()),mem_univ _,rfl⟩

lemma one_dict (hu : Canonical U 1) : ∃ a r, U = dict a r := by
  change ∃ (e : Unit ↪ Fin n) (σ : Unit → ℤˣ), ∀ x, U x = σ () * x (e ()) at hu
  obtain ⟨e,σ,h⟩ := hu
  exact ⟨e (),σ (),funext h⟩

/-- Equation (18), in the two possible sign orientations. -/
lemma rotate18 {i j : Fin n} {r z : ℤˣ}
    (h : ForkAt T (dict i r) (dict j z) c d 1) :
    ∃ L R, Canonical L 1 ∧ Canonical R 1 ∧ ForkAt T L R i j 1 := by
  have hi := (dict_data i r).2
  have hj := (dict_data j z).2
  have ij : i ≠ j := by simpa [hi,hj] using h.disjoint
  have hc := h.freshA
  have hd := h.freshB
  have hs := h.support
  rw [hi,hj] at hc hd hs
  simp at hc hd
  have he (x : Cube n) := h.eval x
  simp only [one_mul,dict] at he
  by_cases hr : r = z
  · subst z
    refine ⟨dict c r,dict d r,(dict_data c r).1,(dict_data d r).1,ij,?_,?_,?_,?_,?_⟩
    · simp [(dict_data c r).2,(dict_data d r).2,Ne.symm hc.1,Ne.symm hd.1]
    · simp [(dict_data c r).2,(dict_data d r).2,Ne.symm hc.2,Ne.symm hd.2]
    · simp [(dict_data c r).2,(dict_data d r).2,h.distinct]
    · simp only [hs,(dict_data c r).2,(dict_data d r).2,singleton_union]; rw [union_comm]
    · intro x
      rw [he,one_mul]
      unfold dict
      by_cases h1 : x c = x d <;> by_cases h2 : x i = x j
      · rw [ite_eq_left h1,ite_eq_left h2]; ac_rfl
      · rw [ite_eq_left h1,ite_eq_right h2,h1]; ac_rfl
      · rw [ite_eq_right h1,ite_eq_left h2,h2]; ac_rfl
      · rw [ite_eq_right h1,ite_eq_right h2,Int.units_ne_iff_eq_neg.mp h1,Int.units_ne_iff_eq_neg.mp h2]
        simp only [neg_mul]; ac_rfl
  · have hz := Int.units_ne_iff_eq_neg.mp (Ne.symm hr)
    subst z
    refine ⟨dict d r,dict c r,(dict_data d r).1,(dict_data c r).1,ij,?_,?_,?_,?_,?_⟩
    · simp [(dict_data c r).2,(dict_data d r).2,Ne.symm hc.1,Ne.symm hd.1]
    · simp [(dict_data c r).2,(dict_data d r).2,Ne.symm hc.2,Ne.symm hd.2]
    · simp [(dict_data c r).2,(dict_data d r).2,h.distinct.symm]
    · simp only [hs,(dict_data c r).2,(dict_data d r).2,singleton_union]
      rw [union_comm, pair_comm c d]
    · intro x
      rw [he,one_mul]
      unfold dict
      by_cases h1 : x c = x d <;> by_cases h2 : x i = x j
      · rw [ite_eq_left h1,ite_eq_left h2,h1]; ac_rfl
      · rw [ite_eq_left h1,ite_eq_right h2]; ac_rfl
      · rw [ite_eq_right h1,ite_eq_left h2,h2,Int.units_ne_iff_eq_neg.mp h1]
        simp only [neg_mul,mul_neg,neg_neg]; ac_rfl
      · rw [ite_eq_right h1,ite_eq_right h2,Int.units_ne_iff_eq_neg.mp h2]
        simp only [neg_mul,mul_neg]; ac_rfl

lemma pair_order (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∈ ({a,b} : Finset _)) (hd : d ∈ ({a,b} : Finset _)) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  simp at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all

lemma found_rotate (h : ForkAt T U V c d 1) (hu : Canonical U (k+1)) (hv : Canonical V (k+1))
    (hab : a ≠ b) (hw : w = c ∨ w = d) (hl : Locked T w a b 1) :
    Found T a b (k+2) := by
  obtain ⟨r,eq⟩ := h.selector_lock hw hl
  have rev (x : Cube n) (hx : x a ≠ 1 * x b) : V x = r * U x := by
    rw [eq x hx,← mul_assoc,Int.units_mul_self,one_mul]
  have sub := confined hab h.disjoint eq (can_nonempty hv)
  have sub' := confined hab h.disjoint.symm rev (can_nonempty hu)
  have hk : k = 0 := by
    have hc := card_le_card sub
    have he := hu.count
    rw [relevantSet_eq_relSet] at he
    rw [card_pair hab,he] at hc
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel,pow_succ] at hc
      have hp : 0 < (2:ℕ)^k := by positivity
      omega
  subst k
  obtain ⟨i,u,rfl⟩ := one_dict hu
  obtain ⟨j,v,rfl⟩ := one_dict hv
  obtain ⟨L,R,hL,hR,hh⟩ := rotate18 h
  rw [(dict_data i u).2] at sub
  rw [(dict_data j v).2] at sub'
  exact found_order hh hL hR (pair_order hab hh.distinct (sub (mem_singleton_self _))
    (sub' (mem_singleton_self _)))

lemma no_small {m : ℕ} (hm : m ≤ 1) (hc : Canonical T m)
    (hab : a ≠ b) (hne : (onlyOn T a b 1).Nonempty) : False := by
  obtain ⟨ha,hb⟩ := exclusive_pair hab hne
  have hs : ({a,b} : Finset _) ⊆ relSet T := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  have h := card_le_card hs
  rw [card_pair hab, ← relevantSet_eq_relSet,hc.count,show m-1=0 by omega] at h
  norm_num at h

theorem classification4C (m : ℕ) : Classification4C m := by
  induction m with
  | zero =>
    intro n T hc a b hab hne
    exact (no_small (by decide : 0 ≤ 1) hc hab hne).elim
  | succ m ih =>
    intro n T hc a b hab hne
    cases m with
    | zero => exact (no_small (by decide : 1 ≤ 1) hc hab hne).elim
    | succ k =>
      obtain ⟨c,d,U,V,hu,hv,h⟩ := canonical_positive_fork hc
      by_cases free : (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b)
      · obtain ⟨w,hw⟩ := hne
        obtain ⟨hr,ha,hb,hl⟩ := (exclusive_iff hab).mp hw
        rw [h.support,mem_union,mem_union,mem_insert,mem_singleton] at hr
        rcases hr with hs | hw' | hw'
        · exact found_rotate h hu hv hab hs hl
        · have hn : (onlyOn U a b 1).Nonempty :=
            ⟨w,(exclusive_iff hab).mpr ⟨hw',ha,hb,(h.child_lock hw' free).mp hl⟩⟩
          exact found_lift h hab hv hn (ih U hu hab hn)
        · have hn : (onlyOn V a b 1).Nonempty :=
            ⟨w,(exclusive_iff hab).mpr ⟨hw',ha,hb,(h.swap.child_lock hw' free).mp hl⟩⟩
          exact found_lift h.swap hab hu hn (ih V hv hab hn)
      · refine found_order h hu hv (pair_order hab h.distinct ?_ ?_)
        · by_contra hn
          simp at hn
          exact free (.inl hn)
        · by_contra hn
          simp at hn
          exact free (.inr hn)

end MaximalRelevantVariables.Uniqueness
open MaximalRelevantVariables.Uniqueness
#print axioms rotate18
#print axioms classification4C

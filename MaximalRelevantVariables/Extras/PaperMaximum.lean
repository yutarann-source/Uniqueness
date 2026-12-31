module
public import Synchronized
public import AffineBinders

/-! Section 11. Optimize over signed copies on the relevant coordinates only. -/
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness.Paper
open Finset
open scoped Classical
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def core (D : (ι → ℤˣ) → ℝ) (x : ↥(rel D) → ℤˣ) : ℝ :=
  D (fun i => if h : i ∈ rel D then x ⟨i,h⟩ else 1)

def inc (D : (ι → ℤˣ) → ℝ) : ↥(rel D) ↪ ι :=
  ⟨Subtype.val, Subtype.val_injective⟩

lemma recover (D : (ι → ℤˣ) → ℝ) (y : ι → ℤˣ) :
    core D (sEmb (inc D) 1 y) = D y := by
  apply dependsOn_rel D
  intro i hi
  simp [hi,sEmb,inc]

def tag (B : Finset ι) : Option (Finset ι) := if 1 < B.card then some B else none

/-- Only nontrivial blocks are named. The distinguished set J is recorded separately. -/
def Copy (D : (ι → ℤˣ) → ℝ) (φ : (κ → ℤˣ) → ℝ) (b : κ → Option (Finset ι)) : Prop :=
  ∃ (e : ↥(rel D) ↪ κ) (s : ↥(rel D) → ℤˣ) (q : ℤˣ),
    φ = (fun x => sgn q * core D (sEmb e s x)) ∧
    ∀ i, b (e i) = tag (blockOf (supp D) i.val)

lemma rel_sign (q : ℤˣ) (φ : (κ → ℤˣ) → ℝ) :
    rel (fun x => sgn q * φ x) = rel φ := by
  ext i
  simp only [mem_rel, ne_eq, mul_right_inj' (sgn_ne_zero q)]

lemma supp_sign (q : ℤˣ) (φ : (κ → ℤˣ) → ℝ) :
    supp (fun x => sgn q * φ x) = supp φ := by
  ext x
  simp [mem_supp,sgn_ne_zero]

lemma core_rel (D : (ι → ℤˣ) → ℝ) : rel (core D) = univ := by
  have h := rel_comp_sEmb (inc D) (1 : ↥(rel D) → ℤˣ) (core D)
  simp only [recover] at h
  apply eq_univ_of_forall
  intro i
  obtain ⟨j,hj,hji⟩ := mem_map.mp (h ▸ i.property : i.val ∈ (rel (core D)).map (inc D))
  exact (show j = i from Subtype.ext hji) ▸ hj

abbrev Label (ι : Type) := Option (Finset ι) × ℕ

def rule (D : (ι → ℤˣ) → ℝ) : CopyRule (Label ι) where
  Holds := fun φ lab => Copy D φ (fun i => (lab i).1)
  transport := by
    rintro κ κ' _ _ _ _ φ lab lab' ρ σ ⟨e,s,q,he,hb⟩ hl
    refine ⟨e.trans ρ, fun i => s i * σ (e i), q, ?_, ?_⟩
    · rw [he]
      funext w
      apply congrArg (fun z => sgn q * core D z)
      funext i
      simp only [sEmb,Function.Embedding.trans_apply,mul_assoc]
    · intro i
      have hm : e i ∈ rel φ := by
        rw [he,rel_sign,rel_comp_sEmb,core_rel]
        exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
      exact (congrArg Prod.fst (hl _ hm)).trans (hb i)

def refineLab (b : κ → Option (Finset ι)) (i : κ) : Label ι :=
  (b i, if b i = none then (Fintype.equivFin κ i).val else 0)

omit [DecidableEq κ] in
lemma tags {D : (ι → ℤˣ) → ℝ} {e : ↥(rel D) ↪ κ} {b : κ → Option (Finset ι)}
    (hb : ∀ i, b (e i) = tag (blockOf (supp D) i.val)) (i j : ↥(rel D)) :
    refineLab b (e i) = refineLab b (e j) ↔ Linked (supp D) i.val j.val := by
  constructor
  · intro h
    have H := congrArg Prod.fst h
    change b (e i) = b (e j) at H
    by_cases hn : b (e j) = none
    · have h' := congrArg Prod.snd h
      simp only [refineLab,H,hn,ite_true] at h'
      have hij := e.injective ((Fintype.equivFin κ).injective (Fin.ext h'))
      subst j
      exact mem_blockOf.mp (mem_blockOf_self _ _)
    · rw [hb] at hn
      rw [hb,hb] at H
      unfold tag at hn H
      split_ifs at H with hi hj <;> simp_all only [ite_true,ite_false,reduceCtorEq,
        not_true_eq_false,Option.some.injEq]
      apply mem_blockOf.mp
      rw [H]
      exact mem_blockOf_self _ _
  · intro h
    have heq : blockOf (supp D) i.val = blockOf (supp D) j.val := by
      ext k
      rw [mem_blockOf,mem_blockOf]
      exact ⟨h.symm.trans,h.trans⟩
    by_cases hij : i = j
    · rw [hij]
    have hc : 1 < (blockOf (supp D) j.val).card :=
      one_lt_card.mpr ⟨i.val,mem_blockOf.mpr h.symm,j.val,mem_blockOf_self _ _,fun h => hij (Subtype.ext h)⟩
    simp [refineLab,hb,heq,tag,hc]

def Family (D : (ι → ℤˣ) → ℝ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ)
    (b : κ → Option (Finset ι)) : Prop :=
  (∀ j ∈ J, Copy D (deriv j (toReal f)) b) ∧
  (∀ j ∈ J, ∀ l ∈ J, j ∉ rel (deriv l (toReal f))) ∧ (∀ x, indF f J x = 1)

def mass (D : (ι → ℤˣ) → ℝ) := ((supp D).card : ℝ) / 2 ^ Fintype.card ι

lemma invariants {D : (ι → ℤˣ) → ℝ} {φ : (κ → ℤˣ) → ℝ} {b : κ → Option (Finset ι)}
    (hD : 0 < mass D) (h : Copy D φ b) :
    mass φ = mass D ∧ (rel φ).card = (rel D).card ∧ eqCount (supp φ) = eqCount (supp D) ∧
    ∀ a ∈ rel φ, ∀ z ∈ rel φ, refineLab b a = refineLab b z ↔ Linked (supp φ) a z := by
  obtain ⟨e,s,q,rfl,hb⟩ := h
  have hn : (supp (core D)).Nonempty := by
    have hc : 0 < (supp D).card := by
      by_contra! h
      simp [mass,Nat.eq_zero_of_le_zero h] at hD
    obtain ⟨y,hy⟩ := card_pos.mp hc
    exact ⟨sEmb (inc D) 1 y,mem_supp.mpr (by rw [recover]; exact mem_supp.mp hy)⟩
  have h0 := transfer_sEmb (inc D) 1 hn (fun _ => ()) (fun _ => ()) (fun _ _ => rfl)
  have h1 := transfer_sEmb e s hn (fun _ => ()) (fun _ => ()) (fun _ _ => rfl)
  simp only [recover] at h0
  unfold mass
  rw [supp_sign,rel_sign]
  refine ⟨h1.1.trans h0.1.symm,h1.2.1.trans h0.2.1.symm,
    h1.2.2.1.trans h0.2.2.1.symm,?_⟩
  rw [rel_comp_sEmb]
  intro a ha z hz
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := mem_map.mp hz
  rw [tags hb,linked_sEmb_iff]
  have hl := linked_sEmb_iff (inc D) 1 (core D) i j
  simp only [recover] at hl
  exact hl

theorem liftFamily {D : (ι → ℤˣ) → ℝ} {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ}
    {b : κ → Option (Finset ι)} (hD : 0 < mass D) (H : Family D f J b) :
    Managed (rule D) (mass D) (rel D).card (eqCount (supp D)) f J (refineLab b) := by
  have E := fun j hj => invariants hD (H.1 j hj)
  refine ⟨⟨fun j hj => (E j hj).1,fun j hj => (E j hj).2.1,
    fun j hj => (E j hj).2.2.1,fun x => le_of_eq (H.2.2 x),?_,
    fun j hj a ha z hz => ((E j hj).2.2.2 a ha z hz).mp,H.2.1⟩,H.1⟩
  intro j hj a z haz hl
  have hn : (supp (deriv j (toReal f))).Nonempty := by
    have h := (E j hj).1.symm ▸ hD
    apply card_pos.mp
    by_contra! hc
    simp [mass,Nat.eq_zero_of_le_zero hc] at h
  exact ((E j hj).2.2.2 a (mem_rel_of_linked haz hl hn) z
    (mem_rel_of_linked haz.symm hl.symm hn)).mpr hl

lemma fromTracked {D : (ι → ℤˣ) → ℝ} {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ}
    {lab : κ → Finset ι} {I : ℝ} {r c : ℕ}
    (H : Tracked D (blockOf (supp D)) I r c f J lab) (hc : ∀ x, indF f J x = 1) :
    Family D f J (fun i => tag (lab i)) := by
  refine ⟨?_,H.notMem_rel,hc⟩
  intro j hj
  obtain ⟨e,s,he,hl⟩ := H.copies j hj
  refine ⟨(inc D).trans e,fun i => s i.val,1,?_,fun i => congrArg tag (hl _ i.property)⟩
  rw [he]
  funext x
  rw [sgn_one,one_mul,← recover D (sEmb e s x)]
  apply congrArg (core D)
  funext i
  simp [inc,sEmb]

open MaximalRelevantVariables.L7 MaximalRelevantVariables.L8

/-- The selected witness has a full partition and the binder conclusion.
The upper bound quantifies over all paper families, including smaller ambient types. -/
def Optimal (D : (ι → ℤˣ) → ℝ) (d : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
    (P : Partition f (eqCount (supp D)) (2 ^ eqCount (supp D)))
    (lab : κ → Label ι) (J : Finset κ),
    Bad d f ∧ Family D f J (fun i => (lab i).1) ∧ (∀ j, P.idx j ∈ J) ∧
    (∀ i ∈ J, ∃ j, P.idx j = i) ∧ L8.Labelled P lab ∧
    (∀ y, (Iset P y).Nonempty →
      (∃ z, P.bind y z = 1 ∧ ∀ x, P.bind y x = 1 ↔
        ∀ S, fourier (P.bind y) S ≠ 0 → chi S x = chi S z ∧ (chi S z = 1 ∨ chi S z = -1)) ∧
      (∀ x, P.bind y (flip y x) = P.bind y x) ∧
      (∀ x, deriv y (toReal f) x ≠ 0 → P.bind y x = 1) ∧
      (y ∉ P.Z → ∀ j, j ∈ Iset P y ↔ ∃ x ∈ P.A j, flip y x ∈ P.A j ∧ f (flip y x) ≠ f x)) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (g : (τ → ℤˣ) → ℤˣ)
      (K : Finset τ) (b : τ → Option (Finset ι)), Bad d g → Family D g K b → pot g K ≤ pot f J

theorem paperMaximum {d : ℕ} {f₀ : (ι → ℤˣ) → ℤˣ}
    (hb : Bad d f₀) (inv : InverseAt d) {i₀ : ι} (hi₀ : i₀ ∈ relSet f₀) :
    Optimal (deriv i₀ (toReal f₀)) d := by
  let D := deriv i₀ (toReal f₀)
  have hI : 0 < mass D := (infl_pos_iff f₀ i₀).mpr hi₀
  obtain ⟨κ₁, _, _, f₁, P₁, hf₁, _, _, J₁, lab₁, hJ₁, hsub⟩ :=
    tracked_partition (restrictedClass inv) (f₀ := f₀) hb hi₀
  have hc : ∀ x, indF f₁ J₁ x = 1 := by
    intro x
    obtain ⟨j,hj⟩ := P₁.cover x
    rw [P₁.eq_hull j] at hj
    refine le_antisymm (hJ₁.le_one x) ?_
    unfold indF
    exact le_trans (le_of_eq (ite_eq_left hj : (if x ∈ hull (supp (deriv (P₁.idx j) (toReal f₁))) then (1:ℝ) else 0) = 1).symm)
      (single_le_sum (f := fun l => if x ∈ hull (supp (deriv l (toReal f₁))) then (1:ℝ) else 0)
        (fun l _ => by split <;> norm_num) (hsub j))
  obtain ⟨τ,_,_,f,P,lab,J,hf,hJ,hs,hcov,hQ,hL⟩ :=
    maximize_cover (rule D) inv hI hf₁ (liftFamily hI (fromTracked hJ₁ hc)) hc
  refine ⟨τ,inferInstance,inferInstance,f,P,lab,J,hf,⟨hJ.copies,hJ.notMem_rel,hcov⟩,hs,?_,hL,
    fun _ hy => affine_binders hL hy,?_⟩
  · intro i hi
    obtain ⟨x,hx⟩ := hJ.toGood.supp_nonempty hI hi
    obtain ⟨j,hj⟩ := P.cover x
    rw [P.eq_hull j] at hj
    exact ⟨j,flat_unique hJ.le_one (hs j) hi hj (subset_hull _ hx)⟩
  intro υ _ _ g K b hg H
  exact hQ υ g K (refineLab b) ⟨hg,inv⟩ (liftFamily hI H) H.2.2

end MaximalRelevantVariables.Uniqueness.Paper


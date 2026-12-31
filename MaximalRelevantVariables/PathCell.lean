module
public import MaximalRelevantVariables.Branch
public import MaximalRelevantVariables.PathDecomposition
public import MaximalRelevantVariables.EnergyGap

@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {n t k : ℕ} {T P U V f : BooleanFunction n} {ps : Fin t → Selector n}
  {H : Cube n → ℝ}



inductive Node : ℕ → Type
  | root {k : ℕ} : Node (k+1)
  | underLeft {k : ℕ} : Node k → Node (k+1)
  | underRight {k : ℕ} : Node k → Node (k+1)

namespace Node
variable {k n : ℕ}
abbrev Idx (k : ℕ) := (tree k).Index

def upL (k : ℕ) : Idx k ↪ Idx (k+1) :=
  Function.Embedding.inl.trans Function.Embedding.inl
def upR (k : ℕ) : Idx k ↪ Idx (k+1) :=
  Function.Embedding.inr.trans Function.Embedding.inl
def top (k : ℕ) (j : Fin 2) : Idx (k+1) := Sum.inr j

def sel : {k : ℕ} → Node k → Fin 2 → Idx k
  | _+1, root, i => top _ i
  | _+1, underLeft v, i => upL _ (sel v i)
  | _+1, underRight v, i => upR _ (sel v i)

def selectorPair (v : Node k) := (v.sel 0, v.sel 1)

def child : {k : ℕ} → Node k → Bool → Finset (Idx k)
  | k+1, root, b => if b then univ.map (upL k) else univ.map (upR k)
  | _+1, underLeft v, b => (child v b).map (upL _)
  | _+1, underRight v, b => (child v b).map (upR _)

def left (v : Node k) := v.child true
def right (v : Node k) := v.child false

def pathUp : {k : ℕ} → Node k → List (Idx k × Idx k)
  | _+1, root => []
  | k+1, underLeft v => (top k 0,top k 1) ::
      (pathUp v).map (Prod.map (upL k) (upL k))
  | k+1, underRight v => (top k 0,top k 1) ::
      (pathUp v).map (Prod.map (upR k) (upR k))

def depth (v : Node k) := v.pathUp.length

theorem unique_selector {v w : Node k} {i j : Fin 2}
    (h : v.sel i = w.sel j) : v = w := by
  induction v with
  | root => cases w <;> first | rfl | cases h
  | underLeft v ih =>
    cases w with
    | root => cases h
    | underLeft w => exact congrArg underLeft (ih ((upL _).injective h))
    | underRight w => cases h
  | underRight v ih =>
    cases w with
    | root => cases h
    | underLeft w => cases h
    | underRight w => exact congrArg underRight (ih ((upR _).injective h))

theorem disjoint_selectors (e : Idx k ↪ Fin n) {v w : Node k} (h : v ≠ w)
    (i j : Fin 2) : e (v.sel i) ≠ e (w.sel j) :=
  fun he => h (unique_selector (e.injective he))

theorem depth_lt (v : Node k) : v.depth < k := by
  induction v with
  | root => simp [depth,pathUp]
  | underLeft v ih => simpa [depth,pathUp] using ih
  | underRight v ih => simpa [depth,pathUp] using ih

end Node

def agreesAt (ps : Fin t → Selector n) (i : Fin t) (x : Cube n) : Prop :=
  x (ps i).a = (ps i).sign * x (ps i).b

open Classical in
noncomputable def pathCell (ps : Fin t → Selector n) (J : Finset (Fin t)) :=
  univ.filter (fun x => ∀ i ∈ J, agreesAt ps i x)

lemma mem_pathCell {J : Finset (Fin t)} {x : Cube n} :
    x ∈ pathCell ps J ↔ ∀ i ∈ J, agreesAt ps i x := by simp [pathCell]

theorem pathCell_count (h : PathData T P ps H) (J : Finset (Fin t)) :
    (pathCell ps J).card * 2 ^ J.card = 2 ^ Fintype.card (Fin n) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have hu : pathCell ps ∅ = univ := by ext; simp [mem_pathCell]
    rw [hu, card_univ]
    simp [Cube]
  | @insert i J hi ih =>
    let S := pathCell ps J
    let g := flip (ps i).a
    have stays (x : Cube n) (hx : x ∈ S) : g x ∈ S := by
      apply mem_pathCell.mpr
      intro j hj
      have hd := disjoint_left.mp (h.separate i j (by rintro rfl; contradiction))
        (show (ps i).a ∈ (ps i).coords by simp [Selector.coords])
      have ha : (ps j).a ≠ (ps i).a := by
        intro e
        exact hd (by simp [Selector.coords, e])
      have hb : (ps j).b ≠ (ps i).a := by
        intro e
        exact hd (by simp [Selector.coords, e])
      simpa only [agreesAt, g, flip, Function.update_of_ne ha, Function.update_of_ne hb]
        using (show agreesAt ps j x from mem_pathCell.mp hx j hj)
    have toggles (x : Cube n) : agreesAt ps i (g x) ↔ ¬ agreesAt ps i x := by
      simp only [agreesAt, g, flip, Function.update_self,
        Function.update_of_ne (h.distinct i).symm, neg_eq_iff_eq_neg,
        ← Int.units_ne_iff_eq_neg]
    have eq : (S.filter (agreesAt ps i)).card = (S.filter (fun x => ¬ agreesAt ps i x)).card := by
      apply card_bij' (fun x _ => g x) (fun x _ => g x)
      · intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨stays x hx, fun hn => (toggles x).mp hn he⟩
      · intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨stays x hx, (toggles x).mpr he⟩
      · exact fun x _ => flip_flip _ x
      · exact fun x _ => flip_flip _ x
    have add := card_filter_add_card_filter_not (s := S) (agreesAt ps i)
    rw [← eq, ← mul_two] at add
    have ins : pathCell ps (insert i J) = S.filter (agreesAt ps i) := by
      ext x
      simp [S, mem_pathCell, and_comm]
    rw [ins, card_insert_of_notMem hi, pow_succ', ← mul_assoc, add]
    exact ih

theorem pathCell_flat (h : PathData T P ps H) :
    IsFlat (pathCell ps univ) ∧ eqCount (pathCell ps univ) = t := by
  let F := pathCell ps univ
  have hc : F.card * 2 ^ t = 2 ^ Fintype.card (Fin n) := by
    simpa only [card_univ, Fintype.card_fin] using pathCell_count h univ
  have hn : F.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, zero_mul] at hc
    exact (by positivity : 0 < (2 : ℕ) ^ Fintype.card (Fin n)).ne hc
  have hf : hull F = F := by
    refine Subset.antisymm ?_ (subset_hull _)
    intro z hz
    apply mem_pathCell.mpr
    intro i hi
    have aux (x) (hx : x ∈ F) : x (ps i).a * x (ps i).b = (ps i).sign := by
      rw [show x (ps i).a = _ from mem_pathCell.mp hx i hi, mul_assoc, Int.units_mul_self, mul_one]
    obtain ⟨x,hx⟩ := hn
    have he := (mem_hull.mp hz (ps i).a (ps i).b
      (fun u hu v hv => (aux u hu).trans (aux v hv).symm) x hx).trans (aux x hx)
    unfold agreesAt
    rw [← he, mul_assoc, Int.units_mul_self, mul_one]
  refine ⟨⟨hn,hf⟩, ?_⟩
  have hcard := card_hull_mul hn
  rw [hf, ← hc] at hcard
  have he := Nat.eq_of_mul_eq_mul_left (card_pos.mpr hn) hcard
  have hm : StrictMono (fun r : ℕ => (2 : ℕ) ^ r) := by
    apply strictMono_nat_of_lt_succ
    intro r
    rw [pow_succ]
    have hr : 0 < (2 : ℕ) ^ r := by positivity
    omega
  exact hm.injective he

theorem path_degree (ps : Fin t → Selector n) : DegLE (PathProduct ps) t := by
  have hs (i : Fin n) : DegLE (chi {i}) 1 := by simpa using degLE_chi {i}
  have hd (j : Fin t) : DegLE (ps j).factor 1 := by
    refine (((hs (ps j).a).add ((hs (ps j).b).const_mul (sgn (ps j).sign))).const_mul
      (1 / 2)).congr fun x => ?_
    simp only [Selector.factor, chi_singleton]
    ring
  unfold PathProduct
  simpa only [card_univ, Fintype.card_fin] using
    (DegLE.prod_card (f := fun j => (ps j).factor) univ (fun j _ => hd j))

theorem path_indicator (ps : Fin t → Selector n) (x : Cube n) :
    PathProduct ps x ^ 2 = if x ∈ pathCell ps univ then 1 else 0 := by
  rw [PathProduct, ← prod_pow]
  split
  next hx =>
    apply prod_eq_one
    intro i hi
    rw [factor_eval, ite_eq_left (show x (ps i).a = _ from mem_pathCell.mp hx i hi), sgn_sq]
  next hx =>
    rw [mem_pathCell] at hx
    push Not at hx
    obtain ⟨i,hi,he⟩ := hx
    apply prod_eq_zero hi
    unfold agreesAt at he
    rw [factor_eval, ite_eq_right he]
    norm_num

theorem path_zero (h : PathData T P ps H) (x : Cube n) (hx : x ∈ pathCell ps univ) :
    H x = 0 := by
  have e := h.squares x
  rw [path_indicator, ite_eq_left hx] at e
  nlinarith

theorem pathCell_iff (ps : Fin t → Selector n) (x : Cube n) :
    x ∈ pathCell ps univ ↔ PathProduct ps x ≠ 0 := by
  have he := path_indicator ps x
  by_cases hx : x ∈ pathCell ps univ
  · rw [ite_eq_left hx] at he
    exact iff_of_true hx (fun hz => by rw [hz] at he; norm_num at he)
  · rw [ite_eq_right hx] at he
    exact iff_of_false hx (fun hn => hn (by nlinarith))

theorem path_restriction (h : PathData T P ps H) (W : Cube n → ℝ)
    (hf : ∀ x, toReal f x = H x + PathProduct ps x * W x) (x : Cube n) :
    toReal f x - H x = (if x ∈ pathCell ps univ then toReal f x else 0) ∧
    (x ∈ pathCell ps univ → W x = toReal f x * PathProduct ps x ∧ W x ^ 2 = 1) := by
  by_cases hx : x ∈ pathCell ps univ
  · have hh := path_zero h x hx
    have hq := path_indicator ps x
    rw [ite_eq_left hx] at hq
    have hw : W x = toReal f x * PathProduct ps x := by
      rw [hf, hh, zero_add, mul_comm (PathProduct ps x), mul_assoc, ← sq, hq, mul_one]
    refine ⟨by rw [hh, sub_zero, ite_eq_left hx], fun _ => ⟨hw, ?_⟩⟩
    rw [hw, mul_pow, toReal_sq, hq, mul_one]
  · have hz := not_ne_iff.mp (mt (pathCell_iff ps x).mpr hx)
    exact ⟨by rw [hf, hz, zero_mul, add_zero, sub_self, ite_eq_right hx],
      fun he => False.elim (hx he)⟩

/-- The selected node includes exact child sets, after orienting its signed inputs. -/
structure Selected (T f : BooleanFunction n) (a b : Fin n) (k t : ℕ) where
  P : BooleanFunction n
  U : BooleanFunction n
  V : BooleanFunction n
  path : TreePath P (k + 2) t T
  fork : ForkAt P U V a b 1
  left : Canonical U (k + 1)
  right : Canonical V (k + 1)
  plus : relSet U = onlyOn f a b 1
  minus : relSet V = onlyOn f a b (-1)


/-- The oriented child embeddings give equality of sets, not just of sizes. -/
def selectedOfImages {a b : Fin n} (path : TreePath P (k+2) t T)
    (fork : ForkAt P U V a b 1)
    (l r : (tree k).Index ↪ Fin n) (σ τ : (tree k).Index → ℤˣ)
    (hl : ∀ x, U x = (tree k).eval (fun i => σ i * x (l i)))
    (hr : ∀ x, V x = (tree k).eval (fun i => τ i * x (r i)))
    (hx : univ.map l = onlyOn f a b 1) (hy : univ.map r = onlyOn f a b (-1)) :
    Selected T f a b k t where
  P := P
  U := U
  V := V
  path := path
  fork := fork
  left := ⟨l,σ,hl⟩
  right := ⟨r,τ,hr⟩
  plus := (signed_support U l σ hl).trans hx
  minus := (signed_support V r τ hr).trans hy

theorem selected_nonroot {a b : Fin n} (v : Selected T f a b k t)
    (ht : 0 < t) (ih : ∀ j, 1 ≤ j → j < k + 2 + t → UniqueAt j)
    (hf : DegLE (toReal f) (k + 2 + t)) (hg : Canonical T (k + 2 + t))
    (ha : ∀ x, x a = x b → f x = T x) : Canonical f (k + 2 + t) := by
  obtain ⟨hp,hu,_,_,ps,H,data,_⟩ :=
    canonical_path_positive hg v.path v.fork v.left v.right
  obtain ⟨flat,cnt⟩ := pathCell_flat data
  have hn : (onlyOn f a b 1).Nonempty := by
    rw [← v.plus, ← card_pos, hu]
    have h : 0 < (2 : ℕ)^k := by positivity
    omega
  refine nonroot_from_positive (H := H) (Q := PathProduct ps) v.fork.distinct hn flat (by omega : 1 ≤ k + 2)
    (by omega) (by omega) ih hf hg hp data.outside (pathProduct_outside data)
    data.expansion ?_ (path_indicator ps) (path_zero data) ?_ ha
    (path_diagonal_average data v.fork f ha)
  · rw [cnt]
    exact path_degree ps
  · rw [v.fork.support, v.plus, v.minus, union_assoc]


theorem selected_recovery {a b : Fin n} (v : Selected T f a b k t)
    (ih : ∀ j, 1 ≤ j → j < k + 2 + t → UniqueAt j)
    (hf : IsMax (k + 2 + t) f) (hg : Canonical T (k + 2 + t))
    (ha : ∀ x, x a = x b → f x = T x) : Canonical f (k + 2 + t) := by
  by_cases ht : 0 < t
  · exact selected_nonroot v ht ih hf.1 hg ha
  have ht0 : t = 0 := by omega
  subst t
  have eq : v.P = T := by
    have aux {p g : BooleanFunction n} (h : TreePath p (k + 2) 0 g) : p = g := by
      cases h
      rfl
    exact aux v.path
  refine root_from_positive v.fork.distinct v.left ?_ v.plus hf (ih _ (by omega) (by omega))
  intro x
  let y := Function.update x a (x b)
  have he : y a = y b := by simp [y, v.fork.distinct.symm]
  have hu : v.U y = v.U x := by
    apply agree
    intro i hi
    have hne : i ≠ a := fun e => v.fork.freshA (mem_union_left _ (e ▸ hi))
    exact Function.update_of_ne hne _ _
  simp only [onSide, one_mul]
  change f y = _
  rw [ha y he, show T y = v.P y from congrFun eq.symm y, v.fork.eval, one_mul, ite_eq_left he, hu]
  simp [y]

/-- Pull the doubled function back along the identity on old variables and a
bijection from fresh variables to the negative exclusive set. -/
noncomputable def renameDouble (f : BooleanFunction n) (a b : Fin n)
    (r : ↥(onlyOn f a b 1) ≃ ↥(onlyOn f a b (-1))) : BooleanFunction n :=
  fun x => dbl a b 1 (onlyOn f a b 1) f (Sum.elim x (fun j => x (r j)))

theorem renameDouble_on_positive {a b : Fin n}
    (r : ↥(onlyOn f a b 1) ≃ ↥(onlyOn f a b (-1))) (x : Cube n)
    (he : x a = x b) : f x = renameDouble f a b r x := by
  simp [renameDouble, dbl, he, Int.units_mul_self]


theorem signed_support_on {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (f : (ι → ℤˣ) → ℤˣ)
    (e : (tree k).Index ↪ ι) (σ : (tree k).Index → ℤˣ)
    (he : ∀ x, f x = (tree k).eval (fun i => σ i * x (e i))) :
    relSet f = univ.map e := by
  ext j
  rw [mem_relSet, mem_map]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hn
    apply hx
    rw [he, he x]
    congr 1
    funext i
    rw [Function.update_of_ne (show e i ≠ j from fun h => hn ⟨i, mem_univ i, h⟩)]
  · rintro ⟨i, _, rfl⟩
    obtain ⟨y, hy⟩ := tree_all_relevant k i
    let x := Function.extend e (fun j => (σ j)⁻¹ * y j) (fun _ => (1 : ℤˣ))
    have hx (j) : σ j * x (e j) = y j := by
      unfold x
      rw [e.injective.extend_apply, mul_inv_cancel_left]
    refine ⟨x, ?_⟩
    rw [he, he x, funext hx]
    have hu : (fun j => σ j * Function.update x (e i) (-x (e i)) (e j)) =
        Function.update y i (-y i) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [hx]
      · rw [Function.update_of_ne (e.injective.ne h), Function.update_of_ne h, hx]
    rw [hu]
    exact hy

/-- The ambient substitution identifies variables, but only outside the support. -/
theorem renameDouble_canonical {a b : Fin n} (hab : a ≠ b) {d : ℕ}
    (r : ↥(onlyOn f a b 1) ≃ ↥(onlyOn f a b (-1)))
    (hg : CanonicalOn (dbl a b 1 (onlyOn f a b 1) f) d) :
    Canonical (renameDouble f a b r) d := by
  let X := onlyOn f a b 1
  let G := dbl a b 1 X f
  let p : (Fin n ⊕ ↥X) → Fin n := Sum.elim id (fun j => (r j).val)
  have miss (j : ↥X) : Sum.inl (r j).val ∉ relSet G := by
    have hy := (r j).property
    have hja : (r j).val ≠ a := fun e => notMem_onlyOn_left f a b (-1) (Eq.mp (congrArg (fun z => z ∈ onlyOn f a b (-1)) e) hy)
    have hjb : (r j).val ≠ b := fun e => notMem_onlyOn_right f a b (-1) (Eq.mp (congrArg (fun z => z ∈ onlyOn f a b (-1)) e) hy)
    have ho := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    rw [neg_neg] at ho
    exact fun h => ho ((inl_mem_relSet_dbl_of_ne f hab 1
      (notMem_onlyOn_left f a b 1) (notMem_onlyOn_right f a b 1) hja hjb).mp h)
  have inj : Set.InjOn p (↑(relSet G) : Set (Fin n ⊕ ↥X)) := by
    rintro (i|i) hi (j|j) hj he
    · exact congrArg Sum.inl (show i = j from he)
    · change i = (r j).val at he
      subst i
      exact False.elim (miss j hi)
    · change (r i).val = j at he
      subst j
      exact False.elim (miss i hj)
    · exact congrArg Sum.inr (r.injective (Subtype.ext he))
  obtain ⟨e,σ,he⟩ := hg
  have hm (i) : e i ∈ relSet G := by
    rw [signed_support_on G e σ he]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let E : (tree (d-1)).Index ↪ Fin n :=
    ⟨p ∘ e, fun i j h => e.injective (inj (hm i) (hm j) h)⟩
  refine ⟨E,σ,fun x => ?_⟩
  have hx : Sum.elim x (fun j : ↥X => x (r j)) = fun i => x (p i) := by
    funext i
    cases i <;> rfl
  unfold renameDouble
  rw [hx]
  exact he _

theorem renamed_recovery {a b : Fin n}
    (r : ↥(onlyOn f a b 1) ≃ ↥(onlyOn f a b (-1)))
    (v : Selected (renameDouble f a b r) f a b k t)
    (ih : ∀ j, 1 ≤ j → j < k + 2 + t → UniqueAt j)
    (hf : IsMax (k + 2 + t) f) (hg : CanonicalOn (dbl a b 1 (onlyOn f a b 1) f) (k + 2 + t)) :
    Canonical f (k + 2 + t) :=
  selected_recovery v ih hf (renameDouble_canonical v.fork.distinct r hg) (renameDouble_on_positive r)

theorem renameDouble_exclusive {a b : Fin n} (hab : a ≠ b)
    (r : ↥(onlyOn f a b 1) ≃ ↥(onlyOn f a b (-1))) :
    onlyOn (renameDouble f a b r) a b 1 = onlyOn f a b 1 ∧
    onlyOn (renameDouble f a b r) a b (-1) = onlyOn f a b (-1) := by
  let X := onlyOn f a b 1
  let Y := onlyOn f a b (-1)
  let A := onSide a b 1 f
  let T := renameDouble f a b r
  have xpos {j} (h : j ∈ X) : j ∈ relSet A := (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have yneg {j} (h : j ∈ Y) : j ∉ relSet A := by
    have e := (mem_sdiff.mp (mem_sdiff.mp h).1).2
    rw [neg_neg] at e
    exact e
  let p : Fin n → Fin n := fun i =>
    if h : i ∈ X then (r ⟨i,h⟩).val else if g : i ∈ Y then (r.symm ⟨i,g⟩).val else i
  have px {i} (h : i ∈ X) : p i = (r ⟨i,h⟩).val := by simp [p,h]
  have py {i} (h : i ∈ Y) : p i = (r.symm ⟨i,h⟩).val := by
    have hn : i ∉ X := fun e => yneg h (xpos e)
    simp [p,hn,h]
  have po {i} (h : i ∉ X) (g : i ∉ Y) : p i = i := by simp [p,h,g]
  have inv : Function.Involutive p := by
    intro i
    by_cases h : i ∈ X
    · rw [px h, py (r ⟨i,h⟩).property]
      simp
    by_cases g : i ∈ Y
    · rw [py g, px (r.symm ⟨i,g⟩).property]
      simp
    rw [po h g, po h g]
  let e : Fin n ≃ Fin n := ⟨p,p,inv,inv⟩
  have plus : onSide a b 1 T = A := by
    funext x
    exact (renameDouble_on_positive r (Function.update x a (1 * x b))
      (by simp [hab.symm])).symm
  have minus : onSide a b (-1) T = comap e A := by
    funext x
    let y := Function.update x a (-1 * x b)
    let w : Fin n ⊕ ↥X → ℤˣ := Sum.elim y (fun j => y (r j))
    have wy : w (.inl a) * w (.inl b) ≠ 1 := by
      change y a * y b ≠ 1
      simp [y, hab.symm, Int.units_mul_self]
    let z := otherPt a X w
    have za : z a = x b := by
      have hn : a ∉ X := notMem_onlyOn_left f a b 1
      unfold z otherPt
      rw [dite_eq_right hn, ite_eq_left rfl]
      change -Function.update x a (-1 * x b) a = x b
      rw [Function.update_self, neg_one_mul, neg_neg]
    have zb : z b = x b := by
      have hn : b ∉ X := notMem_onlyOn_right f a b 1
      unfold z otherPt
      rw [dite_eq_right hn, ite_eq_right hab.symm]
      exact Function.update_of_ne hab.symm (-1 * x b) x
    change dbl a b 1 X f w = A (fun i => x (p i))
    have hz : f z = A z := by
      unfold A onSide
      rw [one_mul, ← show z a = z b from za.trans zb.symm, Function.update_eq_self]
    rw [dbl_of_mul_ne f wy]
    refine hz.trans (agree A ?_)
    intro i hi
    by_cases h : i ∈ X
    · have hne : (r ⟨i,h⟩).val ≠ a := fun eq =>
        notMem_onlyOn_left f a b (-1)
          (Eq.mp (congrArg (fun j => j ∈ Y) eq) (r ⟨i,h⟩).property)
      rw [px h]
      simp only [z, otherPt, dite_eq_left h, w, Sum.elim_inr, y, Function.update_of_ne hne]
    · have hia : i ≠ a := by
        intro he
        subst i
        obtain ⟨u,hu⟩ := mem_relSet.mp hi
        simp [A, onSide, hab.symm] at hu
      rw [po h (fun g => yneg g hi)]
      unfold z otherPt
      rw [dite_eq_right h, ite_eq_right hia]
      exact Function.update_of_ne hia (-1 * x b) x
  have hm (i : Fin n) : i ∈ relSet (comap e A) ↔ p i ∈ relSet A := by
    rw [mem_relSet,mem_relSet]
    have h := isRel_comap e A (e.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h
  change onlyOn T a b 1 = X ∧ onlyOn T a b (-1) = Y
  have hboth (i : Fin n) :
      (i ∈ onlyOn T a b 1 ↔ i ∈ X) ∧ (i ∈ onlyOn T a b (-1) ↔ i ∈ Y) := by
    have hp : i ∈ onlyOn T a b 1 ↔ (i ∈ relSet A ∧ p i ∉ relSet A) ∧ i ∉ ({a,b} : Finset _) := by
      simp only [onlyOn, plus, minus, mem_sdiff, hm]
    have hn : i ∈ onlyOn T a b (-1) ↔ (p i ∈ relSet A ∧ i ∉ relSet A) ∧ i ∉ ({a,b} : Finset _) := by
      simp only [onlyOn, neg_neg, plus, minus, mem_sdiff, hm]
    rw [hp,hn]
    by_cases h : i ∈ X
    · have hy : i ∉ Y := fun g => yneg g (xpos h)
      have ho : p i ∉ relSet A := by rw [px h]; exact yneg (r ⟨i,h⟩).property
      have hh := (mem_sdiff.mp h).2
      have hi := xpos h
      tauto
    by_cases g : i ∈ Y
    · have ho : p i ∈ relSet A := by rw [py g]; exact xpos (r.symm ⟨i,g⟩).property
      have hh := (mem_sdiff.mp g).2
      have hi := yneg g
      tauto
    rw [po h g]
    tauto
  exact ⟨Finset.ext fun i => (hboth i).1, Finset.ext fun i => (hboth i).2⟩

/-- The classification of disappearing coordinates, formulated solely for canonical functions. -/
def Classification4C (d : ℕ) : Prop :=
  ∀ {n : ℕ} (T : BooleanFunction n), Canonical T d →
    ∀ {a b : Fin n}, a ≠ b → (onlyOn T a b 1).Nonempty →
      ∃ k t, d = k + 2 + t ∧ Nonempty (Selected T T a b k t)

theorem positive_inverse_of_classification {d : ℕ} (hc : Classification4C d)
    (ih : ∀ j, 1 ≤ j → j < d → UniqueAt j) (hf : IsMax d f)
    {a b : Fin n} (hab : a ≠ b) (hne : (onlyOn f a b 1).Nonempty)
    (hg : CanonicalOn (dbl a b 1 (onlyOn f a b 1) f) d) : Canonical f d := by
  let r := Fintype.equivOfCardEq (show Fintype.card ↥(onlyOn f a b 1) =
      Fintype.card ↥(onlyOn f a b (-1)) by simpa using card_onlyOn_eq f hf hab)
  obtain ⟨hp,hm⟩ := renameDouble_exclusive hab r
  obtain ⟨k,t,rfl,⟨v⟩⟩ := hc _ (renameDouble_canonical hab r hg) hab (hp.symm ▸ hne)
  exact renamed_recovery r
    ⟨v.P,v.U,v.V,v.path,v.fork,v.left,v.right,v.plus.trans hp,v.minus.trans hm⟩ ih hf hg

end MaximalRelevantVariables.Uniqueness
open MaximalRelevantVariables.Uniqueness
#print axioms pathCell_flat
#print axioms path_degree
#print axioms path_indicator
#print axioms selected_nonroot
#print axioms path_restriction
#print axioms renameDouble_canonical
#print axioms renameDouble_exclusive
#print axioms positive_inverse_of_classification
#print axioms renamed_recovery
#print axioms Node.disjoint_selectors
#print axioms Node.depth_lt

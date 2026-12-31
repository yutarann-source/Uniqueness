module

public import MaximalRelevantVariables.Grafting
public import MaximalRelevantVariables.Extremizers
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace MaximalRelevantVariables.Uniqueness

open Finset
variable {n k t : ℕ} {P T U V : BooleanFunction n}

/-- A normalized fork. The distinguished child is active for x a = s * x b. -/
structure ForkAt (T U V : BooleanFunction n) (a b : Fin n) (s : ℤˣ) : Prop where
  distinct : a ≠ b
  freshA : a ∉ relSet U ∪ relSet V
  freshB : b ∉ relSet U ∪ relSet V
  disjoint : Disjoint (relSet U) (relSet V)
  support : relSet T = {a,b} ∪ (relSet U ∪ relSet V)
  eval : ∀ x, T x = if x a = s * x b then x a * U x else x a * V x

/-- A path is specified by the actual sequence of forks, without H or Q. -/
inductive TreePath (P : BooleanFunction n) (m : ℕ) : ℕ → BooleanFunction n → Prop
  | here : TreePath P m 0 P
  | step {t : ℕ} {T U V : BooleanFunction n} {a b : Fin n} {s : ℤˣ}
      (node : ForkAt T U V a b s) (sibling : Canonical V (m + t))
      (below : TreePath P m t U) : TreePath P m (t + 1) T

structure Selector (n : ℕ) where
  a : Fin n
  b : Fin n
  sign : ℤˣ

noncomputable def Selector.factor (p : Selector n) (x : Cube n) : ℝ :=
  (sgn (x p.a) + sgn p.sign * sgn (x p.b)) / 2

def Selector.coords (p : Selector n) : Finset (Fin n) := {p.a,p.b}

noncomputable def PathProduct (ps : Fin t → Selector n) (x : Cube n) : ℝ :=
  ∏ j, (ps j).factor x

/-- All ancestor coordinates are distinct and outside the selected node. -/
structure PathData (T P : BooleanFunction n) (ps : Fin t → Selector n)
    (H : Cube n → ℝ) : Prop where
  included : relSet P ⊆ relSet T
  distinct : ∀ i, (ps i).a ≠ (ps i).b
  location : ∀ i, (ps i).coords ⊆ relSet T \ relSet P
  separate : ∀ i j, i ≠ j → Disjoint (ps i).coords (ps j).coords
  outside : ∀ x y, (∀ i ∉ relSet P, x i = y i) → H x = H y
  expansion : ∀ x, toReal T x = H x + PathProduct ps x * toReal P x
  squares : ∀ x, H x ^ 2 + PathProduct ps x ^ 2 = 1
  orthogonal : ∀ x, H x * PathProduct ps x = 0

lemma pathProduct_outside {ps : Fin t → Selector n} {H : Cube n → ℝ}
    (h : PathData T P ps H) (x y : Cube n) (he : ∀ i ∉ relSet P, x i = y i) :
    PathProduct ps x = PathProduct ps y := by
  refine prod_congr rfl fun j _ => ?_
  have ha := (mem_sdiff.mp (h.location j (show (ps j).a ∈ (ps j).coords by
    simp [Selector.coords]))).2
  have hb := (mem_sdiff.mp (h.location j (show (ps j).b ∈ (ps j).coords by
    simp [Selector.coords]))).2
  rw [Selector.factor, Selector.factor, he _ ha, he _ hb]

lemma factor_eval (p : Selector n) (x : Cube n) :
    p.factor x = if x p.a = p.sign * x p.b then sgn (x p.a) else 0 := by
  rw [Selector.factor, ← sgn_mul]
  split
  next h => rw [h]; ring
  next h => rw [sgn_eq_neg_of_ne h]; ring

/-- Lemma 4C', induction on the number of ancestors. -/
theorem canonical_path_decomp {m : ℕ} (path : TreePath P m t T) :
    ∃ (ps : Fin t → Selector n) (H : Cube n → ℝ), PathData T P ps H := by
  induction path with
  | here =>
    refine ⟨Fin.elim0, fun _ => 0, Subset.rfl, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ _ _ => rfl, ?_, ?_, ?_⟩
    all_goals simp [PathProduct]
  | @step t T U V a b s node _ _ ih =>
    obtain ⟨ps, H, h⟩ := ih
    let p : Selector n := ⟨a,b,s⟩
    let qs : Fin (t + 1) → Selector n := Fin.cons p ps
    let K : Cube n → ℝ := fun x =>
      if x a = s * x b then sgn (x a) * H x else sgn (x a) * toReal V x
    have hprod (x : Cube n) : PathProduct qs x =
        (if x a = s * x b then sgn (x a) else 0) * PathProduct ps x := by
      simp only [PathProduct, Fin.prod_univ_succ, qs, Fin.cons_zero, Fin.cons_succ]
      rw [factor_eval]
    have hsub : relSet U ⊆ relSet T := by
      rw [node.support]
      exact fun _ hi => mem_union_right _ (mem_union_left _ hi)
    have fresh : ∀ i ∈ p.coords, i ∉ relSet U := by
      intro i hi
      simp only [p, Selector.coords, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact fun hz => node.freshA (mem_union_left _ hz)
      · exact fun hz => node.freshB (mem_union_left _ hz)
    have hd (j : Fin t) : Disjoint p.coords (ps j).coords := by
      exact disjoint_left.mpr fun i hi hj => fresh i hi (mem_sdiff.mp (h.location j hj)).1
    refine ⟨qs, K, h.included.trans hsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact node.distinct
      | succ j => simp only [qs, Fin.cons_succ]; exact h.distinct j
    · intro i
      cases i using Fin.cases with
      | zero =>
        change p.coords ⊆ _
        intro j hj
        exact mem_sdiff.mpr ⟨by rw [node.support]; exact mem_union_left _ hj,
          fun hz => fresh j hj (h.included hz)⟩
      | succ j =>
        simp only [qs, Fin.cons_succ]
        intro z hz
        obtain ⟨hu, hn⟩ := mem_sdiff.mp (h.location j hz)
        exact mem_sdiff.mpr ⟨hsub hu, hn⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun hn => False.elim (hn rfl)
      · intro _
        simp only [qs, Fin.cons_zero, Fin.cons_succ]
        exact hd _
      · intro _
        simp only [qs, Fin.cons_zero, Fin.cons_succ]
        exact (hd _).symm
      · intro hn
        simp only [qs, Fin.cons_succ]
        exact h.separate _ _ (fun he => hn (congrArg Fin.succ he))
    · intro x y he
      have ha := he a (fun hz => node.freshA (mem_union_left _ (h.included hz)))
      have hb := he b (fun hz => node.freshB (mem_union_left _ (h.included hz)))
      have hv : V x = V y := agree V fun i hi =>
        he i fun hz => disjoint_left.mp node.disjoint (h.included hz) hi
      simp only [K, ha, hb, h.outside x y he, toReal, hv]
    · intro x
      rw [hprod]
      change sgn (T x) = _
      rw [node.eval x]
      unfold K
      split
      · rw [sgn_mul]
        change sgn (x a) * toReal U x = _
        rw [h.expansion]
        ring
      · simp [sgn_mul, toReal]
    · intro x
      rw [hprod]
      unfold K
      split
      · simp only [mul_pow, sgn_sq, one_mul, h.squares]
      · simp [mul_pow, toReal_sq]
    · intro x
      rw [hprod]
      unfold K
      split
      · rw [mul_mul_mul_comm, h.orthogonal, mul_zero]
      · simp

lemma signed_child (hu : Canonical U k) (s : ℤˣ) :
    Canonical (fun x => s * U x) k := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hu
  · simpa using hu.neg

/-- Normalize the signs of both root inputs in an arbitrary signed embedding.
The sign s records which physical side selects the first child. -/
theorem canonical_fork (hc : Canonical T (k + 2)) :
    ∃ (a b : Fin n) (s : ℤˣ) (U V : BooleanFunction n),
      Canonical U (k + 1) ∧ Canonical V (k + 1) ∧ ForkAt T U V a b s := by
  change ∃ (e : SwitchIdx (tree k).Index ↪ Fin n)
      (σ : SwitchIdx (tree k).Index → ℤˣ), ∀ x, T x =
        switch (tree k).eval (fun i => σ i * x (e i)) at hc
  obtain ⟨e, σ, he⟩ := hc
  let l : (tree k).Index ↪ Fin n :=
    Function.Embedding.inl.trans (Function.Embedding.inl.trans e)
  let r : (tree k).Index ↪ Fin n :=
    Function.Embedding.inr.trans (Function.Embedding.inl.trans e)
  let a := e (.inr 0)
  let b := e (.inr 1)
  let α := σ (.inr 0)
  let β := σ (.inr 1)
  let σl := fun i => σ (.inl (.inl i))
  let σr := fun i => σ (.inl (.inr i))
  let u : BooleanFunction n := fun x => (tree k).eval (fun i => σl i * x (l i))
  let v : BooleanFunction n := fun x => (tree k).eval (fun i => σr i * x (r i))
  have hu : Canonical u (k + 1) := ⟨l, σl, fun _ => rfl⟩
  have hv : Canonical v (k + 1) := ⟨r, σr, fun _ => rfl⟩
  have scale (g : BooleanFunction n) : relSet (fun x => α * g x) = relSet g := by
    ext i
    simp [mem_relSet, IsRel]
  have hl := signed_support (k := k) u l σl (fun _ => rfl)
  have hr := signed_support (k := k) v r σr (fun _ => rfl)
  have ht : relSet T = univ.map e := signed_support (k := k + 1) T e σ he
  refine ⟨a, b, α * β, _, _, signed_child hu α, signed_child hv α, ?_⟩
  constructor
  · simp [a, b]
  · rw [scale, scale, hl, hr]
    simp [a, l, r]
  · rw [scale, scale, hl, hr]
    simp [b, l, r]
  · rw [scale, scale, hl, hr]
    refine disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    obtain ⟨j, _, hj⟩ := mem_map.mp hw
    have h := e.injective (show e (.inl (.inr j)) = e (.inl (.inl i)) from hj)
    simp at h
  · rw [scale, scale, hl, hr, ht]
    ext z
    simp only [mem_union, mem_insert, mem_singleton, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨((i | j) | q), rfl⟩
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · fin_cases q
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
    · rintro ((rfl | rfl) | (⟨i, rfl⟩ | ⟨j, rfl⟩))
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inl (.inl i), rfl⟩
      · exact ⟨.inl (.inr j), rfl⟩
  · intro x
    rw [he x]
    change (if α * x a = β * x b then α * x a * u x else α * x a * v x) = _
    have hi : α * x a = β * x b ↔ x a = α * β * x b := by
      constructor
      · intro h
        rw [mul_assoc, ← h, ← mul_assoc, Int.units_mul_self, one_mul]
      · intro h
        rw [h, ← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul]
    rw [if_congr hi rfl rfl]
    split <;> ac_rfl

theorem ForkAt.swap {a b : Fin n} {s : ℤˣ} (h : ForkAt T U V a b s) :
    ForkAt T V U a b (-s) := by
  refine ⟨h.distinct, by rw [union_comm]; exact h.freshA, by rw [union_comm]; exact h.freshB,
    h.disjoint.symm, by rw [union_comm (relSet V)]; exact h.support, ?_⟩
  intro x
  simp only [h.eval, neg_mul, ← Int.units_ne_iff_eq_neg]
  by_cases he : x a = s * x b <;> simp [he]

/-- Orient the node so the first subtree occurs on the positive diagonal. -/
theorem canonical_positive_fork (hc : Canonical T (k + 2)) :
    ∃ (a b : Fin n) (U V : BooleanFunction n),
      Canonical U (k + 1) ∧ Canonical V (k + 1) ∧ ForkAt T U V a b 1 := by
  obtain ⟨a,b,s,u,v,hu,hv,h⟩ := canonical_fork hc
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨a,b,u,v,hu,hv,h⟩
  · exact ⟨a,b,v,u,hv,hu,by simpa using h.swap⟩

/-- Each permissible depth is realized by a path in any signed canonical copy. -/
theorem exists_tree_path (hc : Canonical T (k + 2 + t)) :
    ∃ P, Canonical P (k + 2) ∧ TreePath P (k + 2) t T := by
  induction t generalizing T with
  | zero => exact ⟨T, hc, .here⟩
  | succ t ih =>
    rw [show k + 2 + (t + 1) = (k + t + 1) + 2 by omega] at hc
    obtain ⟨a,b,s,u,v,hu,hv,h⟩ := canonical_fork hc
    rw [show k + t + 1 + 1 = k + 2 + t by omega] at hu hv
    obtain ⟨p,hp,hpath⟩ := ih hu
    exact ⟨p,hp,.step h hv hpath⟩

/-- Equation (20) with e = k+1. The distinguished pair is part of the node data. -/
theorem canonical_path_positive {a b : Fin n} (hc : Canonical T (k + 2 + t))
    (path : TreePath P (k + 2) t T) (node : ForkAt P U V a b 1)
    (hu : Canonical U (k + 1)) (hv : Canonical V (k + 1)) :
    Canonical P (k + 2) ∧
    (relSet U).card = 3 * 2 ^ k - 2 ∧ (relSet V).card = 3 * 2 ^ k - 2 ∧
    (relSet T).card = 3 * 2 ^ (k + 1 + t) - 2 ∧
    ∃ (ps : Fin t → Selector n) (H : Cube n → ℝ), PathData T P ps H ∧
      ∀ x, x a = x b → toReal T x = H x + sgn (x b) * PathProduct ps x * toReal U x := by
  have hp : Canonical P (k + 2) := by
    have h := graft hu hv node.disjoint node.distinct node.freshA node.freshB
    have eq : P = fun x => if x a = x b then x a * U x else x a * V x := by
      funext x
      simpa only [one_mul] using node.eval x
    rwa [eq]
  obtain ⟨ps,H,data⟩ := canonical_path_decomp path
  refine ⟨hp, ?_, ?_, ?_, ps, H, data, ?_⟩
  · simpa [relevantSet_eq_relSet] using hu.count
  · simpa [relevantSet_eq_relSet] using hv.count
  · rw [← relevantSet_eq_relSet, hc.count, show k + 2 + t - 1 = k + 1 + t by omega]
  · intro x he
    rw [data.expansion]
    have hpx : P x = x b * U x := by rw [node.eval, one_mul, he, ite_eq_left rfl]
    rw [toReal, hpx, sgn_mul, toReal]
    ring

/-- Averaging the two diagonal values cancels the subtree term in (20). -/
theorem path_diagonal_average {a b : Fin n} {ps : Fin t → Selector n}
    {H : Cube n → ℝ} (data : PathData T P ps H) (node : ForkAt P U V a b 1)
    (f : BooleanFunction n) (hf : ∀ x, x a = x b → f x = T x) (x : Cube n) :
    (toReal f (Function.update (Function.update x b 1) a 1) +
     toReal f (Function.update (Function.update x b (-1)) a (-1))) / 2 = H x := by
  let y (s : ℤˣ) := Function.update (Function.update x b s) a s
  have hy (s : ℤˣ) : toReal f (y s) = H x + PathProduct ps x * (sgn s * toReal U x) := by
    have ha : y s a = s := Function.update_self _ _ _
    have hb : y s b = s := by simp [y, node.distinct.symm]
    have same (i) (hia : i ≠ a) (hib : i ≠ b) : y s i = x i := by
      simp only [y, Function.update_of_ne hia, Function.update_of_ne hib]
    have hout : ∀ i ∉ relSet P, y s i = x i := by
      intro i hi
      rw [node.support] at hi
      exact same i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
    have hu : U (y s) = U x := by
      apply agree
      intro i hi
      exact same i (fun e => node.freshA (mem_union_left _ (e ▸ hi)))
        (fun e => node.freshB (mem_union_left _ (e ▸ hi)))
    have he : toReal f (y s) = toReal T (y s) := congrArg sgn (hf _ (ha.trans hb.symm))
    rw [he, data.expansion, data.outside _ _ hout, pathProduct_outside data _ _ hout]
    simp only [toReal, node.eval, ha, hb, one_mul, ite_true, hu, sgn_mul]
  change (toReal f (y 1) + toReal f (y (-1))) / 2 = _
  rw [hy, hy, sgn_neg, sgn_one]
  ring

theorem child_degree_unique {i j : ℕ}
    (h : 3 * 2 ^ i - 2 = 3 * 2 ^ j - 2) : i + 1 = j + 1 := by
  have hi : 0 < (2 : ℕ) ^ i := by positivity
  have hj : 0 < (2 : ℕ) ^ j := by positivity
  have he : (2 : ℕ) ^ i = 2 ^ j := by omega
  have hm : StrictMono (fun r : ℕ => (2 : ℕ) ^ r) := by
    apply strictMono_nat_of_lt_succ
    intro r
    simp only [pow_succ]
    have hr : 0 < (2 : ℕ) ^ r := by positivity
    omega
  exact congrArg Nat.succ (hm.injective he)

/-- Even ambient dummy variables can be discarded from both exterior functions. -/
theorem path_on_Z {ps : Fin t → Selector n} {H : Cube n → ℝ}
    (h : PathData T P ps H) (x y : Cube n)
    (he : ∀ i ∈ relSet T \ relSet P, x i = y i) :
    H x = H y ∧ PathProduct ps x = PathProduct ps y := by
  let z : Cube n := fun i => if i ∈ relSet P then x i else y i
  have hz : ∀ i ∉ relSet P, z i = y i := by
    intro i hi
    simp [z, hi]
  have ht : T x = T z := by
    apply agree
    intro i hi
    by_cases hp : i ∈ relSet P
    · simp [z, hp]
    · exact (he i (mem_sdiff.mpr ⟨hi,hp⟩)).trans (hz i hp).symm
  have hp : P x = P z := by
    apply agree
    intro i hi
    simp [z, hi]
  have hq : PathProduct ps x = PathProduct ps z := by
    refine prod_congr rfl fun j _ => ?_
    have ha := h.location j (show (ps j).a ∈ (ps j).coords by simp [Selector.coords])
    have hb := h.location j (show (ps j).b ∈ (ps j).coords by simp [Selector.coords])
    rw [Selector.factor, Selector.factor, he _ ha, he _ hb, hz _ (mem_sdiff.mp ha).2,
      hz _ (mem_sdiff.mp hb).2]
  refine ⟨?_, hq.trans (pathProduct_outside h z y hz)⟩
  have e : toReal T x = toReal T z := congrArg sgn ht
  rw [h.expansion, h.expansion, hq, show toReal P x = toReal P z from congrArg sgn hp] at e
  exact (add_right_cancel e).trans (h.outside z y hz)

end MaximalRelevantVariables.Uniqueness

open MaximalRelevantVariables.Uniqueness
#print axioms canonical_fork
#print axioms canonical_path_decomp
#print axioms canonical_positive_fork
#print axioms exists_tree_path
#print axioms canonical_path_positive
#print axioms path_diagonal_average
#print axioms child_degree_unique
#print axioms path_on_Z

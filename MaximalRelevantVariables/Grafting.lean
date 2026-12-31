module

public import MaximalRelevantVariables.Canonical

public section

namespace MaximalRelevantVariables.Uniqueness

open Finset
variable {n : ℕ}

/-- The coordinates of a signed copy of G are exactly its relevant variables. -/
theorem signed_support {k : ℕ} (f : BooleanFunction n)
    (e : (tree k).Index ↪ Fin n) (σ : (tree k).Index → ℤˣ)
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

theorem Canonical.count {d : ℕ} {f : BooleanFunction n} (hf : Canonical f d) :
    (relevantSet f).card = 3 * 2 ^ (d - 1) - 2 := by
  obtain ⟨e, σ, he⟩ := hf
  rw [relevantSet_eq_relSet, signed_support f e σ he, card_map, card_univ]
  have := tree_size (d - 1)
  omega

/-- Reassemble two disjoint signed subtrees with a fresh selector pair. -/
theorem graft {k : ℕ} {u v : BooleanFunction n}
    (hu : Canonical u (k + 1)) (hv : Canonical v (k + 1))
    (hdis : Disjoint (relSet u) (relSet v)) {a b : Fin n} (hab : a ≠ b)
    (ha : a ∉ relSet u ∪ relSet v) (hb : b ∉ relSet u ∪ relSet v) :
    Canonical (fun x => if x a = x b then x a * u x else x a * v x) (k + 2) := by
  obtain ⟨l, σ, hl⟩ := hu
  obtain ⟨r, τ, hr⟩ := hv
  have hL (i) : l i ∈ relSet u := by rw [signed_support u l σ hl]; simp
  have hR (i) : r i ∈ relSet v := by rw [signed_support v r τ hr]; simp
  have hLR (i j) : l i ≠ r j := by
    intro he
    exact disjoint_left.mp hdis (hL i) (he.symm ▸ hR j)
  have fresh (z : Fin n) (hz : z ∉ relSet u ∪ relSet v) :
      (∀ i, l i ≠ z) ∧ (∀ j, r j ≠ z) :=
    ⟨fun i e => hz (mem_union_left _ (e ▸ hL i)), fun j e => hz (mem_union_right _ (e ▸ hR j))⟩
  obtain ⟨hla, hra⟩ := fresh a ha
  obtain ⟨hlb, hrb⟩ := fresh b hb
  let e : SwitchIdx (tree k).Index → Fin n :=
    Sum.elim (Sum.elim l r) (fun j => if j = 0 then a else b)
  have hinj : Function.Injective e := by
    rintro ((i | i) | i) ((j | j) | j)
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals simp [e, hab, Ne.symm hab, hLR, fun i j => Ne.symm (hLR i j),
      hla, hra, hlb, hrb, fun i => Ne.symm (hla i), fun i => Ne.symm (hra i),
      fun i => Ne.symm (hlb i), fun i => Ne.symm (hrb i)]
  refine ⟨⟨e, hinj⟩, Sum.elim (Sum.elim σ τ) (fun _ => 1), ?_⟩
  intro x
  simp only [hl x, hr x]
  change _ = switch (tree k).eval (fun i => Sum.elim (Sum.elim σ τ)
    (fun _ : Fin 2 => (1 : ℤˣ)) i * x (e i))
  simp [switch, e]

end MaximalRelevantVariables.Uniqueness

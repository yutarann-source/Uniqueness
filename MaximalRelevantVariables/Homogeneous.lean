module

public import MaximalRelevantVariables.Canonical
public import MaximalRelevantVariables.Rigidity

public section

namespace MaximalRelevantVariables.Uniqueness

open Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {p q : (ι → ℤˣ) → ℝ} {d : ℕ}

lemma PureLevel.add (hp : PureLevel p d) (hq : PureLevel q d) :
    PureLevel (fun x => p x + q x) d := by
  intro S hs
  rw [fourier_add, hp S hs, hq S hs, add_zero]

lemma PureLevel.scale (hp : PureLevel p d) (a : ℝ) :
    PureLevel (fun x => a * p x) d := by
  intro S hs
  rw [fourier_const_mul, hp S hs, mul_zero]

lemma PureLevel.rename (hp : PureLevel p d) (e : ι ↪ κ) (σ : ι → ℤˣ) :
    PureLevel (fun w => p (fun i => σ i * w (e i))) d := by
  have he : (fun w : κ → ℤˣ => p (fun i => σ i * w (e i))) =
      fun w => ∑ S, (fourier p S * chi S σ) * chi (S.map e) w := by
    funext w
    rw [fourier_expansion p]
    apply sum_congr rfl
    intro S _
    rw [← chi_comp_embedding, mul_assoc]
    simp [chi, sgn_mul, prod_mul_distrib]
  rw [he]
  intro T ht
  rw [fourier_sum (φ := fun S w => (fourier p S * chi S σ) * chi (S.map e) w)]
  apply sum_eq_zero
  intro S _
  rw [fourier_const_mul, fourier_chi]
  split
  next h => subst T; rw [card_map] at ht; rw [hp S ht, zero_mul, zero_mul]
  next => rw [mul_zero]

lemma PureLevel.branch (hp : PureLevel p d) (e : ι ↪ κ) (a : κ) (ha : ∀ i, e i ≠ a) :
    PureLevel (fun w => chi {a} w * p (fun i => w (e i))) (d + 1) := by
  have he : (fun w : κ → ℤˣ => chi {a} w * p (fun i => w (e i))) =
      fun w => ∑ S, fourier p S * chi (insert a (S.map e)) w := by
    funext w
    rw [fourier_expansion p, mul_sum]
    apply sum_congr rfl
    intro S _
    have hn : a ∉ S.map e := by simp [ha]
    rw [chi_comp_embedding, chi_singleton, chi, chi, prod_insert hn]
    ring
  rw [he]
  intro T ht
  rw [fourier_sum (φ := fun S w => fourier p S * chi (insert a (S.map e)) w)]
  apply sum_eq_zero
  intro S _
  rw [fourier_const_mul, fourier_chi]
  split
  next h =>
    subst T
    have hn : a ∉ S.map e := by simp [ha]
    rw [card_insert_of_notMem hn, card_map] at ht
    rw [hp S (by omega), zero_mul]
  next => rw [mul_zero]

theorem tree_pure (k : ℕ) : PureLevel (toReal (tree k).eval) (k + 1) := by
  induction k with
  | zero =>
    change PureLevel (ι := Unit) (toReal (fun x : Unit → ℤˣ => x ())) 1
    have he : toReal (fun x : Unit → ℤˣ => x ()) = chi ({()} : Finset Unit) := by
      funext x
      exact (chi_singleton () x).symm
    rw [he]
    intro S hs
    rw [fourier_chi, ite_eq_right (by rintro rfl; simp at hs)]
  | succ k ih =>
    let l : (tree k).Index ↪ SwitchIdx (tree k).Index :=
      Function.Embedding.inl.trans Function.Embedding.inl
    let r : (tree k).Index ↪ SwitchIdx (tree k).Index :=
      Function.Embedding.inr.trans Function.Embedding.inl
    have hl := (ih.branch l (.inr 0) (by intro i; simp [l])).add
      (ih.branch l (.inr 1) (by intro i; simp [l]))
    have hr := (ih.branch r (.inr 0) (by intro i; simp [r])).add
      ((ih.branch r (.inr 1) (by intro i; simp [r])).scale (-1))
    have h := (hl.add hr).scale (1 / 2)
    change PureLevel (toReal (switch (tree k).eval)) (k + 1 + 1)
    convert h using 1
    funext x
    rw [toReal_switch]
    simp only [l, r, Function.Embedding.trans_apply, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply]
    ring

/-- Corollary 23.2 for the canonical class, including unused ambient inputs. -/
theorem Canonical.pure {n : ℕ} {f : BooleanFunction n} (hf : Canonical f d) (hd : 1 ≤ d) :
    PureLevel (toReal f) d := by
  obtain ⟨e, σ, he⟩ := hf
  have h := (tree_pure (d - 1)).rename e σ
  rw [Nat.sub_add_cancel hd] at h
  rw [funext he]
  exact h

theorem Canonical.exact_degree {n : ℕ} {f : BooleanFunction n} (hf : Canonical f d)
    (hd : 1 ≤ d) : degree f = d := by
  have hp := hf.pure hd
  apply le_antisymm
  · exact (degree_le_iff f d).mpr fun S hs => hp S (by omega)
  · by_contra! h
    have hb := (degree_le_iff f (degree f)).mp le_rfl
    have hz : ∀ S, fourier (toReal f) S = 0 := by
      intro S
      by_cases he : S.card = d
      · exact hb S (by omega)
      · exact hp S he
    exact sgn_ne_zero _ (eq_zero_of_fourier_eq_zero hz (fun _ => 1))

end MaximalRelevantVariables.Uniqueness

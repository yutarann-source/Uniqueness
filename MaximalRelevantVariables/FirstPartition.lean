module
public import MaximalRelevantVariables.Classification
public import MaximalRelevantVariables.Transport
public import MaximalRelevantVariables.PartitionEquality
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset

/-- Lemma 4E for either sign on an arbitrary finite coordinate type. -/
theorem inverse_of_induction {d : ℕ} (ih : ∀ j, 1 ≤ j → j < d → UniqueAt j) :
    InverseAt d := inverse_of_classification (classification4C d) ih

/-- An optimized counterexample now produces the labelled partition inside B. -/
theorem first_bad_partition (h : ¬ UniquenessTheorem) :
    ∃ k : ℕ, 1 ≤ k ∧ (∀ j, 1 ≤ j → j ≤ k → UniqueAt j) ∧ InverseAt (k+1) ∧
    ∃ (cfg : BadConfig k) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (g : (κ → ℤˣ) → ℤˣ)
      (P : Partition g (eqCount (supp (deriv cfg.i (toReal cfg.f))))
        (2 ^ eqCount (supp (deriv cfg.i (toReal cfg.f))))),
      Bad (k+1) g ∧
      (∀ j, infl g (P.idx j) = infl cfg.f cfg.i) ∧
      (∀ j, (rel (deriv (P.idx j) (toReal g))).card =
        (rel (deriv cfg.i (toReal cfg.f))).card) ∧
      (P.Z.card = 2 * (2 ^ eqCount (supp (deriv cfg.i (toReal cfg.f))) - 1) →
        ∀ a ∈ P.Z, ∃! b, b ≠ a ∧ ∃ j, Linked (P.A j) a b) ∧
      ∃ (J : Finset κ) (lab : κ → Finset (Fin (Fintype.card (Fin cfg.n)))),
        Good (infl cfg.f cfg.i) (rel (deriv cfg.i (toReal cfg.f))).card
          (eqCount (supp (deriv cfg.i (toReal cfg.f)))) g J lab ∧
        ∀ j, P.idx j ∈ J := by
  obtain ⟨k,hk,ih,⟨cfg⟩⟩ := first_badConfig h
  have inv : InverseAt (k+1) := inverse_of_induction (fun j hj he => ih j hj (by omega))
  have hb : Bad (k+1) cfg.f := ⟨⟨cfg.deg,cfg.card_rel⟩,cfg.noncanonical⟩
  obtain ⟨κ,ft,de,g,P,hg,hI,hR,hl⟩ := partition_of_inverse inv hb cfg.irel
  refine ⟨k,hk,ih,inv,cfg,κ,ft,de,g,P,hg,hI,hR,?_,?_⟩
  · exact partition_unique_partner P.A P.flat P.pairwiseDisjoint P.cover
  · exact hl

/-- Clear one denominator below 2^(k+1), retaining an odd multiplier. -/
lemma clear_one {n k : ℕ} (hn : 0 < n) (hl : n < 2^(k+1)) :
    ∃ c : ℕ, Odd c ∧ n ∣ c * 2^k := by
  induction k generalizing n with
  | zero =>
    norm_num at hl
    have : n = 1 := by omega
    exact ⟨1,odd_one,by simp [this]⟩
  | succ k ih =>
    rcases Nat.even_or_odd n with ⟨u,hu⟩ | ho
    · rw [pow_succ] at hl
      obtain ⟨c,hc,v,hv⟩ := ih (n := u) (by omega) (by omega)
      exact ⟨c,hc,v,by rw [pow_succ,← mul_assoc,hv,hu]; ring⟩
    · exact ⟨n,ho,dvd_mul_right _ _⟩

lemma clear_row {α : Type} (S : Finset α) (n : α → ℕ) {k : ℕ}
    (hn : ∀ i ∈ S, 0 < n i) (hl : ∀ i ∈ S, n i < 2^(k+1)) :
    ∃ c m : ℕ, Odd c ∧ ((c : ℝ) * 2^k) * (∑ i ∈ S, 1 / (n i : ℝ)) = (m : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,odd_one,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨c,m,hc,he⟩ := ih (fun j hj => hn j (mem_insert_of_mem hj))
      (fun j hj => hl j (mem_insert_of_mem hj))
    have hpos := hn i (mem_insert_self _ _)
    obtain ⟨b,hb,v,hv⟩ := clear_one hpos (hl i (mem_insert_self _ _))
    have hdiv : ((b : ℝ) * 2^k) * (1 / (n i : ℝ)) = (v : ℝ) := by
      have hh : (b : ℝ) * 2^k = (n i : ℝ) * v := by exact_mod_cast hv
      rw [hh]
      have hne : (n i : ℝ) ≠ 0 := by positivity
      field_simp
    refine ⟨c*b,c*v+b*m,hc.mul hb,?_⟩
    rw [sum_insert hi]
    push_cast
    rw [← hdiv,← he]
    ring

/-- Lemma 5C: the dyadic obstruction in equation (29) forces a full column. -/
theorem full_column {α : Type} (S : Finset α) (n : α → ℕ) {k : ℕ}
    (hn : ∀ i ∈ S, 0 < n i) (hl : ∀ i ∈ S, n i ≤ 2^(k+1))
    (hr : 1 / (2:ℝ)^(k+1) + (∑ i ∈ S, 1 / (n i : ℝ)) = 1) :
    ∃ i ∈ S, n i = 2^(k+1) := by
  by_contra he
  push Not at he
  obtain ⟨c,m,⟨u,hu⟩,hm⟩ := clear_row S n hn
    (fun i hi => lt_of_le_of_ne (hl i hi) (he i hi))
  have eq : (c:ℝ) + 2*m = 2*((c:ℝ)*2^k) := by
    rw [← hm]
    rw [pow_succ] at hr
    have h' := congrArg (fun z : ℝ => (c:ℝ) * (2^k * 2) * z) hr
    have hcancel : (c:ℝ) * (2^k * 2) * (1 / (2^k * 2)) = c := by field_simp
    rw [mul_add, hcancel, mul_one] at h'
    linarith
  have en : c + 2*m = 2*(c*2^k) := by exact_mod_cast eq
  omega

end MaximalRelevantVariables.Uniqueness
open MaximalRelevantVariables.Uniqueness
#print axioms inverse_of_induction
#print axioms first_bad_partition
#print axioms full_column

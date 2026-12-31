module
public import Solution
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical

structure BoxCover (ι J : Type) (k : ℕ) where
  fixed : J → Finset ι
  value : J → ι → ℤˣ
  size : ∀ j, (fixed j).card = k
  partition : ∀ x : ι → ℤˣ, ∃! j, ∀ i ∈ fixed j, x i = value j i

namespace BoxCover
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {k : ℕ}
    (P : BoxCover ι J k)

def used := univ.biUnion P.fixed
def entry (j : J) (i : ι) : ℝ := if i ∈ P.fixed j then sgn (P.value j i) else 0
def coeff (j : J) (S : Finset ι) := ∏ i ∈ S, P.entry j i

omit [Fintype ι] [Fintype J] in
lemma entry_ne (j : J) (i : ι) : P.entry j i ≠ 0 ↔ i ∈ P.fixed j := by
  by_cases h : i ∈ P.fixed j <;> simp [entry,h,sgn_ne_zero]

omit [Fintype ι] in
lemma mem_used (i : ι) : i ∈ P.used ↔ ∃ j, i ∈ P.fixed j := by simp [used]

omit [Fintype J] in
lemma indicator (x : ι → ℤˣ) (j : J) :
    ∏ i, (1 + P.entry j i * sgn (x i)) =
      if ∀ i ∈ P.fixed j, x i = P.value j i then (2:ℝ)^k else 0 := by
  rw [← prod_subset (subset_univ (P.fixed j)) (fun i _ h => by simp [entry,h])]
  split
  next h =>
    calc
      _ = ∏ _i ∈ P.fixed j, (2:ℝ) := by
        apply prod_congr rfl
        intro i hi
        simp [entry,hi,h i hi];norm_num
      _ = _ := by rw [prod_const,P.size]
  next h =>
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero hi (by simp [entry,hi,sgn_eq_neg_of_ne (Ne.symm he)])

lemma moments (S : Finset ι) :
    ∑ j, P.coeff j S = if S = ∅ then (2:ℝ)^k else 0 := by
  have he (x : ι → ℤˣ) :
      (2:ℝ)^k = ∑ T, (∑ j, P.coeff j T) * chi T x := by
    simp_rw [sum_mul]
    rw [sum_comm]
    have e (j) : (∑ T, P.coeff j T * chi T x) = ∏ i, (1 + P.entry j i * sgn (x i)) := by
      simp only [coeff,chi,← prod_mul_distrib]
      rw [← powerset_univ,← prod_one_add]
    simp_rw [e,P.indicator]
    obtain ⟨j,hj,hu⟩ := P.partition x
    rw [sum_eq_single j]
    · rw [ite_eq_left hj]
    · exact fun i _ hn => ite_eq_right fun h => hn (hu i h)
    · simp
  rw [← fourier_of_eq_sum (φ := fun _ => (2:ℝ)^k) he]
  have h : (fun _ : ι → ℤˣ => (2:ℝ)^k) = fun x => (2:ℝ)^k * chi ∅ x := by ext; simp
  rw [h,fourier_const_mul,fourier_chi]
  by_cases e : S = ∅
  · subst S; simp
  · simp [e,Ne.symm e]

include P in
lemma rows : Fintype.card J = 2^k := by
  have h := P.moments ∅
  simp [coeff] at h
  exact_mod_cast h

def col (j : J) : Option P.used → ℝ
  | none => 1
  | some i => P.entry j i

omit [Fintype ι] in
lemma col_nonzero (i : Option P.used) : ∃ j, P.col j i ≠ 0 := by
  cases i with
  | none =>
    obtain ⟨j,_⟩ := P.partition (fun _ => 1)
    exact ⟨j,one_ne_zero⟩
  | some i =>
    obtain ⟨j,h⟩ := (P.mem_used i).mp i.property
    exact ⟨j,(P.entry_ne _ _).mpr h⟩

lemma col_orth (i l : Option P.used) (hne : i ≠ l) :
    ∑ j, P.col j i * P.col j l = 0 := by
  rcases i with _|i <;> rcases l with _|l
  · contradiction
  · simpa [col,coeff] using P.moments {l.val}
  · simpa [col,coeff] using P.moments {i.val}
  · have h : i.val ≠ l.val := fun e => hne (congrArg some (Subtype.ext e))
    simpa [col,coeff,h] using P.moments {i.val,l.val}

omit [Fintype ι] in
lemma col_sq (j : J) (i : Option P.used) (hi : P.col j i ≠ 0) : P.col j i ^ 2 = 1 := by
  cases i with
  | none => simp [col]
  | some i => simp [col,entry,(P.entry_ne j i).mp hi]

theorem dimension : P.used.card + 1 ≤ 2^k := by
  let v := fun i : Option P.used => fun j => P.col j i
  have li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have e : ∑ l, c l * (∑ j, P.col j l * P.col j i) = 0 := by
      simp_rw [mul_sum,← mul_assoc]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      rw [← sum_mul]
      have h := congrFun hc j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] at h
      rw [h,zero_mul]
    rw [sum_eq_single i (fun l _ hl => by rw [P.col_orth l i hl,mul_zero])
      (by simp)] at e
    have hp : 0 < ∑ j, P.col j i * P.col j i := by
      obtain ⟨j,hj⟩ := P.col_nonzero i
      exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨j,mem_univ _,mul_self_pos.mpr hj⟩
    exact (mul_eq_zero.mp e).resolve_right hp.ne'
  have he := li.fintype_card_le_finrank
  simpa [Module.finrank_pi,P.rows] using he

theorem common (hk : 0 < k) (tight : P.used.card+1 = 2^k) :
    ∃ i, ∀ j, i ∈ P.fixed j := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨j,_⟩ := P.partition (fun _ => 1)
  have hc : Fintype.card (Option P.used) = Fintype.card J := by simp [P.rows,tight]
  obtain ⟨i,hi,hu⟩ := column_at_row P.col none m hc P.rows (fun _ => rfl)
    P.col_sq P.col_nonzero P.col_orth j
  cases i with
  | none => contradiction
  | some i => exact ⟨i.val,fun j => (P.entry_ne j i.val).mp (hu j)⟩

end BoxCover
end MaximalRelevantVariables.Uniqueness

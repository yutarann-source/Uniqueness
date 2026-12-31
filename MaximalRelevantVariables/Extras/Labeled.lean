module
public import RootFibers
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical

def labeled (d : ℕ) := countA d (R d)

theorem root_double_count (k : ℕ) :
    labeled (k+2) * (if k = 0 then 2 else 1) =
      (R (k+2)).choose 2 * ((2*R (k+1)).choose (R (k+1)) * labeled (k+1)^2) := by
  let n := R (k+2)
  let W := powersetCard 2 (univ : Finset (Fin n))
  let w := fun (f : FullCube (k+2) n) (A : Finset (Fin n)) =>
    if HasRoot k f.val.val A then (1:ℕ) else 0
  have hw : W.card = (R (k+2)).choose 2 := by simp [W,n]
  have row (f : FullCube (k+2) n) : ∑ A ∈ W, w f A = if k = 0 then 2 else 1 := by
    have hc := bounded_canon f.val (by omega) (by rw [f.property,card_univ,Fintype.card_fin])
    have he : W.filter (HasRoot k f.val.val) = univ.filter (HasRoot k f.val.val) := by
      ext A
      simp only [W,mem_filter,mem_powersetCard,subset_univ,mem_univ,true_and]
      exact ⟨And.right,fun h => ⟨h.pair,h⟩⟩
    unfold w
    rw [← sum_filter,he,sum_const,root_count hc f.property]
    simp
  have col (A) (hA : A ∈ W) :
      ∑ f, w f A = (2*R (k+1)).choose (R (k+1)) * labeled (k+1)^2 := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hA).2
    unfold w
    rw [← sum_filter,sum_const]
    simpa [Rooted,Fintype.card_subtype,labeled] using rooted_count (k := k) (n := n) rfl hab
  have he := sum_comm (s := (univ : Finset (FullCube (k+2) n))) (t := W) (f := w)
  simp_rw [row] at he
  rw [sum_congr rfl col,sum_const,sum_const,hw,card_univ] at he
  simpa [labeled,countA,n] using he

theorem labeled_one : labeled 1 = 2 := by
  have hr : R 1 = 1 := by have := exact_size 1 le_rfl; norm_num at this; omega
  rw [labeled,hr,count_one]

theorem labeled_two : labeled 2 = 24 := by
  have hr : R 1 = 1 := by have := exact_size 1 le_rfl; norm_num at this; omega
  have h := root_double_count 0
  rw [size_succ,hr,labeled_one] at h
  norm_num [Nat.choose] at h
  omega

theorem labeled_rec (k : ℕ) :
    labeled (k+3) = (R (k+3)).choose 2 *
      ((2*R (k+2)).choose (R (k+2)) * labeled (k+2)^2) := by
  simpa using root_double_count (k+1)

theorem labeled_three : labeled 3 = 1814400 := by
  have hr : R 1 = 1 := by have := exact_size 1 le_rfl; norm_num at this; omega
  rw [labeled_rec 0,labeled_two,size_succ 1,size_succ 0,hr]
  decide

lemma factorial_split (m : ℕ) :
    (2*m+2).choose 2 * ((2*m).choose m * m.factorial^2) * 2 = (2*m+2).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
  rw [show 2*m-m=m by omega] at h
  have h' := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ 2*m+2 by omega)
  rw [Nat.add_sub_cancel,show Nat.factorial 2 = 2 by decide] at h'
  rw [sq,← mul_assoc ((2*m).choose m),h,← h']
  ring

theorem labeled_formula (k : ℕ) :
    labeled (k+2) * 2^(2^k) = 2 * (R (k+2)).factorial := by
  induction k with
  | zero =>
    have hr : R 1 = 1 := by have := exact_size 1 le_rfl; norm_num at this; omega
    rw [labeled_two,size_succ,hr]
    decide
  | succ k ih =>
    rw [labeled_rec k,size_succ (k+1),pow_succ 2 k,pow_mul]
    let m := R (k+2)
    calc
      _ = (2*m+2).choose 2 * ((2*m).choose m * (labeled (k+2) * 2^(2^k))^2) := by
        unfold m
        ring
      _ = _ := by
        rw [ih,← factorial_split]
        unfold m
        ring

end MaximalRelevantVariables.Uniqueness

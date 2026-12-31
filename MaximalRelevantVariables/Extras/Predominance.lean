module
public import Leading
public import Endpoints
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset Filter Asymptotics
open scoped Classical
variable {d n : ℕ}

def exceptions (d n : ℕ) := (univ : Finset (BoundedCube d n)).filter fun f => ¬ Canonical f.val d

lemma bounded_iff_full (hd : 1 ≤ d) (f : BoundedCube d n) :
    Canonical f.val d ↔ (relSet f.val).card = R d :=
  ⟨fun h => canon_size h hd, bounded_canon f hd⟩

theorem exception_count (hd : 1 ≤ d) (n : ℕ) :
    (exceptions d n).card = ∑ j ∈ range (R d), countA d j * n.choose j := by
  let W := powersetCard (R d) (univ : Finset (Fin n))
  let C := (univ : Finset (BoundedCube d n)).filter fun f => Canonical f.val d
  have he := sum_fiberwise_of_maps_to (s := C) (t := W)
    (g := fun f => relSet f.val)
    (fun f hf => mem_powersetCard.mpr ⟨subset_univ _,(bounded_iff_full hd f).mp
      (mem_filter.mp hf).2⟩) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at he
  have hC : C.card = countA d (R d) * n.choose (R d) := by
    rw [← he,mul_comm,← show W.card = n.choose (R d) by simp [W],← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro S hS
    have hs := (mem_powersetCard.mp hS).2
    have e : C.filter (fun f => relSet f.val = S) =
        (univ : Finset (BoundedCube d n)).filter (fun f => relSet f.val = S) := by
      ext f
      simp only [C,mem_filter,mem_univ,true_and,bounded_iff_full hd]
      exact ⟨And.right,fun h => ⟨by rw [h,hs],h⟩⟩
    rw [e,← hs]
    simpa only [Fixed,Fintype.card_subtype] using fixed_count d S
  have tot : C.card + (exceptions d n).card = countB d n := by
    unfold C exceptions countB
    rw [card_filter_add_card_filter_not,card_univ]
  rw [hC,exact_count,sum_range_succ] at tot
  omega

lemma power_choose_bound (j n : ℕ) (hn : 2*j ≤ n) :
    (n:ℝ)^j ≤ (2:ℝ)^j * (j.factorial : ℝ) * n.choose j := by
  have h : n^j ≤ 2^j * n.descFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,pow_succ,Nat.descFactorial_succ]
      calc
        _ ≤ (2^j * n.descFactorial j) * (2*(n-j)) :=
          Nat.mul_le_mul (ih (by omega)) (by omega)
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc] at h
  exact_mod_cast h

lemma inv_count_bound (hd : 1 ≤ d) :
    (fun n => (countB d n : ℝ)⁻¹) =O[atTop] (fun n => (natPower (R d) n)⁻¹) := by
  apply IsBigO.inv_rev
  · apply IsBigO.of_bound ((2:ℝ)^(R d) * (R d).factorial)
    filter_upwards [eventually_ge_atTop (2*R d)] with n hn
    have he : n.choose (R d) ≤ countB d n := by
      rw [exact_count,sum_range_succ]
      exact le_add_left (Nat.le_mul_of_pos_left _ (top_count_pos hd))
    unfold natPower
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact (power_choose_bound _ _ hn).trans (by gcongr)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact fun h => False.elim ((by unfold natPower; positivity : natPower (R d) n ≠ 0) h)

theorem exception_bound (hd : 1 ≤ d) :
    (fun n => ((exceptions d n).card : ℝ)) =O[atTop] natPower (R d-1) := by
  have hs : (∑ j ∈ range (R d), fun n : ℕ => (countA d j : ℝ) * n.choose j)
      =O[atTop] natPower (R d-1) := by
    apply IsBigO.sum
    intro j hj
    have hj' := mem_range.mp hj
    apply IsBigO.const_mul_left
    apply IsBigO.trans _ (natPower_le (i := j) (by omega))
    apply isBigO_of_le
    intro n
    unfold natPower
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact_mod_cast Nat.choose_le_pow n j
  refine hs.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [Finset.sum_apply,exception_count hd]
  push_cast
  rfl

theorem rare_events (hd : 1 ≤ d) (bad : ∀ n, BoundedCube d n → Prop)
    (h : ∀ n f, bad n f → ¬ Canonical f.val d) :
    (fun n => (((univ : Finset (BoundedCube d n)).filter (bad n)).card : ℝ) / countB d n)
      =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) := by
  have hb : (fun n => (((univ : Finset (BoundedCube d n)).filter (bad n)).card : ℝ))
      =O[atTop] natPower (R d-1) := by
    apply IsBigO.trans _ (exception_bound hd)
    apply isBigO_of_le
    intro n
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _,h n f (mem_filter.mp hf).2⟩
  refine (hb.mul (inv_count_bound hd)).congr' ?_ ?_
  · filter_upwards with n
    rw [div_eq_mul_inv]
  · have hr : 1 ≤ R d := by
      have := exact_size d hd
      have : 0 < (2:ℕ)^(d-1) := by positivity
      omega
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold natPower
    rw [show (n:ℝ)^(R d) = (n:ℝ)^(R d-1)*n by rw [← pow_succ,Nat.sub_add_cancel hr]]
    field_simp

theorem predominance (hd : 1 ≤ d) :
    (fun n => ((exceptions d n).card : ℝ) / countB d n)
      =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) :=
  by
    refine (rare_events hd (fun _ f => ¬ Canonical f.val d) (fun _ _ h => h)).congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    unfold exceptions
    congr 3
    ext f
    simp

theorem sensitivity_predominance (hd : 1 ≤ d) :
    (fun n => (((univ : Finset (BoundedCube d n)).filter fun f =>
      ∃ x, sensAt f.val x ≠ d).card : ℝ) / countB d n)
      =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) := by
  refine (rare_events hd (fun _ f => ∃ x, sensAt f.val x ≠ d) ?_).congr' ?_ EventuallyEq.rfl
  · rintro n f ⟨x,hx⟩ hc
    exact hx ((pure_iff_sensitivity f.val d).mp (hc.pure hd) x)
  · filter_upwards with n
    congr 3
    ext f
    simp

end MaximalRelevantVariables.Uniqueness

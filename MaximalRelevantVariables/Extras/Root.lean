module
public import Hitting
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
def jump (f : (ι → ℤˣ) → ℤˣ) (i : ι) (x : ι → ℤˣ) : ℝ :=
  if f (flip i x) = f x then 0 else 1

lemma infl_jump (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl f i = (∑ x, jump f i x) / 2^Fintype.card ι := by
  unfold infl
  congr 1
  rw [← mul_one ((supp _).card : ℝ), ← nsmul_eq_mul, ← sum_const, supp,sum_filter]
  apply sum_congr rfl
  intro x _
  simp [jump,deriv_ne_zero_iff_flip]

lemma infl_signed (f : (ι → ℤˣ) → ℤˣ) (e : ι ↪ κ) (s : ι → ℤˣ) (i : ι) :
    infl (fun w => f (sEmb e s w)) (e i) = infl f i := by
  rw [infl_jump,infl_jump,div_eq_div_iff (by positivity) (by positivity)]
  simpa only [jump,sEmb_flip_self] using sum_comp_sEmb e s (jump f i)

lemma paired_jump (f : (ι → ℤˣ) → ℤˣ) (i : ι) (p : (ι → ℤˣ) ≃ (ι → ℤˣ))
    (h : ∀ x, jump f i x + jump f i (p x) = 1) : infl f i = 1/2 := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => h x)
  rw [sum_add_distrib,p.sum_comp (jump f i),sum_const,card_univ,card_cube] at he
  rw [infl_jump, div_eq_iff (by positivity)]
  simp at he
  linarith

omit [Fintype ι] in
def leftC (x : SwitchIdx ι → ℤˣ) (i : ι) := x (.inl (.inl i))
def rightC (x : SwitchIdx ι → ℤˣ) (i : ι) := x (.inl (.inr i))

omit [Fintype ι] in
lemma root_jump (g : (ι → ℤˣ) → ℤˣ) (j : Fin 2) (x : SwitchIdx ι → ℤˣ) :
    jump (switch g) (.inr j) x =
      if j = 0 then (if g (leftC x) = g (rightC x) then 1 else 0)
      else (if g (leftC x) = g (rightC x) then 0 else 1) := by
  unfold leftC rightC
  fin_cases j <;> by_cases he : x (.inr 0) = x (.inr 1) <;>
    simp [jump,switch,flip,Hit.neg_units_eq_iff_ne,he,neg_mul,
      ← mul_neg,eq_comm (a := g (fun i => x (.inl (.inr i))))]
  all_goals split_ifs <;> simp_all
  exact False.elim (by have := (Hit.neg_units_eq_iff_ne _ _).mpr (Ne.symm he); grind)

lemma root_half (k : ℕ) (j : Fin 2) :
    infl (switch (tree k).eval) (.inr j) = 1/2 := by
  let I := (tree k).Index
  obtain ⟨p,hp⟩ : ∃ p : (SwitchIdx I → ℤˣ) ≃ (SwitchIdx I → ℤˣ),
      ∀ x, (tree k).eval (leftC (p x)) = -(tree k).eval (leftC x) ∧
        rightC (p x) = rightC x := by
    unfold I
    cases k with
    | zero =>
      refine ⟨flipEquiv (.inl (.inl (show (tree 0).Index from ()))), fun x => ?_⟩
      constructor
      · exact Function.update_self (show SwitchIdx (tree 0).Index from .inl (.inl (show (tree 0).Index from ()))) _ x
      · funext i
        exact Function.update_of_ne (a := (show SwitchIdx (tree 0).Index from .inl (.inr i))) (a' := (show SwitchIdx (tree 0).Index from .inl (.inl (show (tree 0).Index from ())))) (by simp)
          (-x (.inl (.inl (show (tree 0).Index from ())))) x
    | succ k =>
      let a : (tree (k+1)).Index := Sum.inr (0:Fin 2)
      let b : (tree (k+1)).Index := Sum.inr (1:Fin 2)
      refine ⟨(flipEquiv (.inl (.inl b))).trans (flipEquiv (.inl (.inl a))), fun x => ?_⟩
      have hh (i : (tree (k+1)).Index) (y : SwitchIdx (tree (k+1)).Index → ℤˣ) :
          leftC (flip (.inl (.inl i)) y) = flip i (leftC y) := by
        funext z
        simp [leftC,flip,Function.update_apply]
      constructor
      · change (tree (k+1)).eval (leftC (flip (.inl (.inl a)) (flip (.inl (.inl b)) x))) = _
        rw [hh,hh]
        exact switch_neg_pair (tree k).eval _
      · funext i
        simp [rightC,flipEquiv,flip]
  apply paired_jump _ _ p
  intro x
  rw [root_jump,root_jump,(hp x).1,(hp x).2]
  simp only [Hit.neg_units_eq_iff_ne]
  split_ifs <;> simp_all


lemma child_inl (g : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl (switch g) (.inl (.inl i)) = infl g i / 2 := by
  let e : ι ↪ SwitchIdx ι := ⟨fun z => .inl (.inl z),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  let f := fun x => g (sEmb e (fun _ => 1) x)
  have he (x : SwitchIdx ι → ℤˣ) :
      jump (switch g) (e i) x + jump (switch g) (e i) (flip (.inr 0) x) = jump f (e i) x := by
    have hf : f = fun y => g (fun z => y (.inl (.inl z))) := by
      funext y
      apply congrArg g
      funext z
      change 1 * y (.inl (.inl z)) = _
      rw [one_mul]
    rw [hf]
    change jump (switch g) (.inl (.inl i)) x + jump (switch g) (.inl (.inl i)) (flip (.inr 0) x) =
      jump (fun y : SwitchIdx ι → ℤˣ => g (fun z => y (.inl (.inl z)))) (.inl (.inl i)) x
    by_cases h : x (.inr 0) = x (.inr 1) <;>
      simp [jump,flip,switch,Hit.neg_units_eq_iff_ne,h,Function.update_apply]
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => he x)
  rw [sum_add_distrib,show (∑ x, jump (switch g) (e i) (flip (.inr 0) x)) =
    ∑ x, jump (switch g) (e i) x from (flipEquiv (show SwitchIdx ι from .inr 0)).sum_comp (jump (switch g) (e i))] at hs
  change infl (switch g) (e i) = _
  rw [← infl_signed g e (fun _ => 1) i,infl_jump,infl_jump]
  unfold f at hs
  rw [← hs]
  ring

lemma child_inr (g : (ι → ℤˣ) → ℤˣ) (i : ι) :
    infl (switch g) (.inl (.inr i)) = infl g i / 2 := by
  let e : ι ↪ SwitchIdx ι := ⟨fun z => .inl (.inr z),fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩
  let f := fun x => g (sEmb e (fun _ => 1) x)
  have he (x : SwitchIdx ι → ℤˣ) :
      jump (switch g) (e i) x + jump (switch g) (e i) (flip (.inr 0) x) = jump f (e i) x := by
    have hf : f = fun y => g (fun z => y (.inl (.inr z))) := by
      funext y
      apply congrArg g
      funext z
      change 1 * y (.inl (.inr z)) = _
      rw [one_mul]
    rw [hf]
    change jump (switch g) (.inl (.inr i)) x + jump (switch g) (.inl (.inr i)) (flip (.inr 0) x) =
      jump (fun y : SwitchIdx ι → ℤˣ => g (fun z => y (.inl (.inr z)))) (.inl (.inr i)) x
    by_cases h : x (.inr 0) = x (.inr 1) <;>
      simp [jump,flip,switch,Hit.neg_units_eq_iff_ne,h,Function.update_apply]
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => he x)
  rw [sum_add_distrib,show (∑ x, jump (switch g) (e i) (flip (.inr 0) x)) =
    ∑ x, jump (switch g) (e i) x from (flipEquiv (show SwitchIdx ι from .inr 0)).sum_comp (jump (switch g) (e i))] at hs
  change infl (switch g) (e i) = _
  rw [← infl_signed g e (fun _ => 1) i,infl_jump,infl_jump]
  unfold f at hs
  rw [← hs]
  ring


lemma tree_half_bound (k : ℕ) (i : SwitchIdx (tree k).Index) :
    infl (switch (tree k).eval) i ≤ 1/2 := by
  induction k with
  | zero =>
    have h : ∀ j, infl (tree 0).eval j = 1 := by
      change ∀ j : Unit, infl (fun x : Unit → ℤˣ => x ()) j = _
      intro j
      rw [infl_jump]
      cases j
      simp [jump,flip]
    rcases i with (i|i)|j
    · rw [child_inl,h]
    · rw [child_inr,h]
    · exact (root_half _ _).le
  | succ k ih =>
    rcases i with (i|i)|j
    · rw [child_inl]; have hh : infl (tree (k+1)).eval i ≤ 1/2 := ih i; linarith
    · rw [child_inr]; have hh : infl (tree (k+1)).eval i ≤ 1/2 := ih i; linarith
    · exact (root_half _ _).le

theorem recognize_root (k : ℕ) (e : SwitchIdx (tree (k+1)).Index ↪ κ)
    (s : SwitchIdx (tree (k+1)).Index → ℤˣ) (i : κ) :
    infl (fun x => switch (tree (k+1)).eval (sEmb e s x)) i = 1/2 ↔
      i = e (.inr 0) ∨ i = e (.inr 1) := by
  constructor
  · intro hh
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [infl_signed] at hh
      rcases j with (j|j)|j
      · rw [child_inl] at hh
        have hb : infl (tree (k+1)).eval j ≤ 1/2 := tree_half_bound k j
        linarith
      · rw [child_inr] at hh
        have hb : infl (tree (k+1)).eval j ≤ 1/2 := tree_half_bound k j
        linarith
      · fin_cases j <;> simp
    · push Not at h
      rw [infl_jump] at hh
      simp [jump,sEmb_flip_of_notMem e s _ h] at hh
  · rintro (rfl|rfl) <;> rw [infl_signed,root_half]


/-- Proposition 23.3, recognition part. The set on the left depends only on f. -/
theorem extremizer_roots {n k : ℕ} (f : BooleanFunction n)
    (hd : degree f ≤ k+3) (hc : (relevantSet f).card = 3*2^(k+2)-2) :
    ∃ a b : Fin n, a ≠ b ∧ ∀ i, infl f i = 1/2 ↔ i = a ∨ i = b := by
  obtain ⟨e,s,he⟩ := uniqueness (k+3) (by omega) f hd hc
  change SwitchIdx (tree (k+1)).Index ↪ Fin n at e
  change SwitchIdx (tree (k+1)).Index → ℤˣ at s
  refine ⟨e (.inr 0), e (.inr 1), fun h => (by decide : (0:Fin 2) ≠ 1)
    (Sum.inr.inj (e.injective h)), fun i => ?_⟩
  rw [funext he]
  exact recognize_root k e s i

end MaximalRelevantVariables.Uniqueness
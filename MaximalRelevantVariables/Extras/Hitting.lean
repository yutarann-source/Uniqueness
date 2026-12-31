module
public import Solution
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem switch_neg_pair (g : (ι → ℤˣ) → ℤˣ) (x : SwitchIdx ι → ℤˣ) :
    switch g (flip (.inr 0) (flip (.inr 1) x)) = -switch g x := by
  simp [switch, flip, neg_mul]
  split <;> rfl

theorem neg_pair_meets {f : (ι → ℤˣ) → ℤˣ} (a b : ι)
    (h : ∀ x, f (flip a (flip b x)) = -f x) (d : ℕ) :
    MeetsDegTerms f d {a,b} := by
  intro T _ hn
  by_contra ht
  have ha : a ∉ T := fun ha => ht ⟨a,mem_inter.mpr ⟨ha,by simp⟩⟩
  have hb : b ∉ T := fun hb => ht ⟨b,mem_inter.mpr ⟨hb,by simp⟩⟩
  have he := ((flipEquiv b).trans (flipEquiv a)).sum_comp (fun x => toReal f x * chi T x)
  change ∑ x, toReal f (flip a (flip b x)) * chi T (flip a (flip b x)) =
    ∑ x, toReal f x * chi T x at he
  simp only [toReal, h, sgn_neg, chi_flip_of_notMem ha, chi_flip_of_notMem hb, neg_mul,
    sum_neg_distrib] at he
  apply hn
  unfold fourier toReal
  rw [show ∑ x, sgn (f x) * chi T x = 0 by linarith, mul_zero]

theorem canonical_pair {n k : ℕ} {f : BooleanFunction n} (hc : Canonical f (k+2)) :
    ∃ S : Finset (Fin n), S.card = 2 ∧ MeetsDegTerms f (k+2) S := by
  obtain ⟨e,σ,he⟩ := hc
  change SwitchIdx (tree k).Index ↪ Fin n at e
  change SwitchIdx (tree k).Index → ℤˣ at σ
  have h : e (.inr 0) ≠ e (.inr 1) := fun h => (by decide : (0:Fin 2) ≠ 1)
    (Sum.inr.inj (e.injective h))
  refine ⟨{e (.inr 0), e (.inr 1)}, by simp [h], neg_pair_meets _ _ ?_ _⟩
  intro x
  rw [he, he]
  change switch (tree k).eval (sEmb e σ (flip (e (.inr 0)) (flip (e (.inr 1)) x))) =
    -switch (tree k).eval (sEmb e σ x)
  rw [sEmb_flip_self, sEmb_flip_self, switch_neg_pair]

theorem singleton_bound {f : (ι → ℤˣ) → ℤˣ} {k : ℕ} (a : ι)
    (hp : PureLevel (toReal f) (k+1)) (h : MeetsDegTerms f (k+1) {a}) :
    (relSet f).card ≤ R k + 1 := by
  let g := fun x : ι → ℤˣ => f x * x a
  have hg : DegLE (toReal g) k := by
    have e : toReal g = fun x => toReal f x * chi {a} x := by
      funext x
      simp [g,toReal,sgn_mul,chi]
    intro T ht
    rw [e, fourier_mul_chi]
    by_contra hn
    let U := symmDiff T {a}
    have hu : U.card = k+1 := Classical.byContradiction fun hne => hn (hp U hne)
    obtain ⟨v,hv⟩ := h U hu hn
    obtain ⟨hv, hv'⟩ := mem_inter.mp hv
    have ha : a ∈ U := (mem_singleton.mp hv') ▸ hv
    have hT : T = U.erase a := by
      rw [← symmDiff_singleton_of_mem ha]
      exact (symmDiff_symmDiff_cancel_right {a} T).symm
    rw [hT,card_erase_of_mem ha,hu] at ht
    omega
  have sub : relSet f ⊆ insert a (relSet g) := by
    intro i hi
    by_cases ha : i = a
    · simp [ha]
    obtain ⟨x,hx⟩ := mem_relSet.mp hi
    refine mem_insert_of_mem (mem_relSet.mpr ⟨x,?_⟩)
    change f (flip i x) * flip i x a ≠ f x * x a
    rw [show flip i x a = x a from Function.update_of_ne (Ne.symm ha) _ _]
    exact fun h => hx (mul_right_cancel h)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_relSet_le_R g hg) 1))

theorem extremizer_hitting {n d : ℕ} (f : BooleanFunction n) (hd : 2 ≤ d)
    (hdeg : degree f ≤ d) (hc : (relevantSet f).card = 3*2^(d-1)-2) :
    (∃ S : Finset (Fin n), S.card = 2 ∧ MeetsDegTerms f d S) ∧
    ∀ S, MeetsDegTerms f d S → 2 ≤ S.card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2] at *
  have hf := uniqueness _ (by omega) f hdeg hc
  refine ⟨canonical_pair hf, ?_⟩
  intro S hs
  obtain ⟨U,hu⟩ := exists_fourier_ne_zero (φ := toReal f) (x := fun _ => 1) (sgn_ne_zero _)
  have hp := hf.pure (by omega)
  have he : U.card = k+2 := Classical.byContradiction fun h => hu (hp U h)
  obtain ⟨a,ha⟩ := hs U he hu
  by_contra! hsmall
  have hcard : S.card = 1 := by have := card_pos.mpr (show S.Nonempty from ⟨a,(mem_inter.mp ha).2⟩); omega
  obtain ⟨i,rfl⟩ := card_eq_one.mp hcard
  have hb := singleton_bound i hp hs
  rw [relevantSet_eq_relSet] at hc
  have hr := exact_size (k+1) (by omega)
  rw [show k+2-1=k+1 by omega, pow_succ] at hc
  rw [Nat.add_sub_cancel] at hr
  have : 0 < (2:ℕ)^k := by positivity
  omega

end MaximalRelevantVariables.Uniqueness

module
public import Root
public import Consequences
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset

theorem linear_hitting {n : ℕ} (f : BooleanFunction n) (hd : degree f ≤ 1)
    (hc : (relevantSet f).card = 1) :
    (∃ S : Finset (Fin n), S.card = 1 ∧ MeetsDegTerms f 1 S) ∧
    ∀ S, MeetsDegTerms f 1 S → 1 ≤ S.card := by
  have hp := (uniqueness 1 le_rfl f hd (by simpa using hc)).pure le_rfl
  constructor
  · rw [relevantSet_eq_relSet] at hc
    refine ⟨relSet f,hc,?_⟩
    intro T ht hn
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨i,mem_inter.mpr ⟨hi,mem_relSet_of_fourier hn hi⟩⟩
  · intro S hs
    obtain ⟨U,hu⟩ := exists_fourier_ne_zero (φ := toReal f) (x := fun _ => 1) (sgn_ne_zero _)
    have he : U.card = 1 := Classical.byContradiction fun h => hu (hp U h)
    obtain ⟨i,hi⟩ := hs U he hu
    exact card_pos.mpr ⟨i,(mem_inter.mp hi).2⟩

theorem sensitivity_average {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℤˣ) :
    ∑ i, infl f i = (∑ x, (sensAt f x : ℝ)) / 2^Fintype.card ι := by
  simp_rw [infl_jump]
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  unfold sensAt
  rw [← mul_one (((univ.filter fun i => f (flip i x) ≠ f x).card) : ℝ),
    ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro i _
  simp [jump]

theorem extremizer_total {n d : ℕ} (f : BooleanFunction n) (hd : 1 ≤ d)
    (hdeg : degree f ≤ d) (hc : (relevantSet f).card = 3*2^(d-1)-2) :
    (∑ i, infl f i) = (d:ℝ) := by
  have hs := (extremizer_level f hd hdeg hc).2.2
  rw [sensitivity_average]
  simp_rw [hs]
  rw [sum_const,card_univ,card_cube,nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

end MaximalRelevantVariables.Uniqueness

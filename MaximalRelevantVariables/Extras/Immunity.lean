module
public import SmallCounts
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {n t : ℕ}

def Immune (t : ℕ) (f : BooleanFunction n) : Prop :=
  ∀ S : Finset (Fin n), S ≠ ∅ → S.card ≤ t → fourier (toReal f) S = 0

def Resilient (t : ℕ) (f : BooleanFunction n) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ t → fourier (toReal f) S = 0

def ConstantSign (f : BooleanFunction n) := ∃ u, ∀ x, f x = u

lemma constant_of_no_mask (f : BooleanFunction n)
    (h : ∀ S : Finset (Fin n), S ≠ ∅ → fourier (toReal f) S = 0) : ConstantSign f := by
  have he (x) : toReal f x = fourier (toReal f) ∅ := by
    rw [fourier_expansion (toReal f) x, sum_eq_single ∅]
    · simp
    · intro S _ hs
      rw [h S hs,zero_mul]
    · simp
  exact ⟨f (fun _ => 1),fun x => sgn_injective ((he x).trans (he _).symm)⟩

lemma constant_spectrum {f : BooleanFunction n} (hc : ConstantSign f) (S : Finset (Fin n)) :
    fourier (toReal f) S = if S = ∅ then sgn (f (fun _ => 1)) else 0 := by
  obtain ⟨u,hu⟩ := hc
  have he : toReal f = fun x => sgn u * chi ∅ x := by funext x; simp [toReal,hu]
  rw [he,fourier_const_mul,fourier_chi,hu]
  by_cases e : S = ∅
  · subst S; simp
  · simp [e,Ne.symm e]

/-- The Fon-Der-Flaass inequality in integer form. -/
theorem fon_bound (f : BooleanFunction n) (hi : Immune t f)
    (hn : ¬ ConstantSign f) (hb : fourier (toReal f) ∅ ≠ 0) :
    3*(t+1) ≤ 2*n := by
  by_contra! h
  apply hn
  apply constant_of_no_mask
  intro M hm
  by_contra hM
  have high (S : Finset (Fin n)) (hs : S ≠ ∅) (hf : fourier (toReal f) S ≠ 0) :
      t < S.card := lt_of_not_ge fun e => hf (hi S hs e)
  have he : symmDiff (∅ : Finset (Fin n)) M = M := by ext; simp [mem_symmDiff]
  apply mul_ne_zero hb hM
  apply fourier_mul_eq_zero_of_unique f (Ne.symm hm) (by rwa [he])
  rw [he]
  intro U hu hv
  by_cases hu' : U = ∅
  · exact .inl hu'
  by_cases e : U = M
  · exact .inr e
  have hv' : symmDiff U M ≠ ∅ := by
    intro he'
    apply e
    ext i
    have hh : i ∉ symmDiff U M := by rw [he'];simp
    simp only [mem_symmDiff] at hh
    tauto
  have sub : symmDiff U M ⊆ Uᶜ ∪ Mᶜ := by
    intro i hi'
    simp only [mem_symmDiff,mem_union,mem_compl] at *
    tauto
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_compl,card_compl,Fintype.card_fin] at hc
  have := high U hu' hu
  have := high M hm hM
  have := high _ hv' hv
  have hU := card_le_univ U
  have hM' := card_le_univ M
  rw [Fintype.card_fin] at hU hM'
  omega

theorem immune_split (h : 2*n < 3*(t+1)) (f : BooleanFunction n) :
    Immune t f ↔ Resilient t f ∨ ConstantSign f := by
  constructor
  · intro hi
    by_cases hc : ConstantSign f
    · exact .inr hc
    left
    intro S hs
    by_cases he : S = ∅
    · subst S
      exact Classical.byContradiction fun hb => h.not_ge (fon_bound f hi hc hb)
    exact hi S he hs
  · rintro (hr|hc) S he hs
    · exact hr S hs
    · rw [constant_spectrum hc,ite_eq_right he]

theorem constant_count (n : ℕ) :
    Fintype.card {f : BooleanFunction n // ConstantSign f} = 2 := by
  let c : ℤˣ → {f : BooleanFunction n // ConstantSign f} :=
    fun u => ⟨fun _ => u,u,fun _ => rfl⟩
  have hc : Function.Bijective c := by
    constructor
    · intro u v e
      exact congrArg (fun z : {f : BooleanFunction n // ConstantSign f} => z.val (fun _ => 1)) e
    · rintro ⟨f,u,hu⟩
      exact ⟨u,Subtype.ext (funext hu).symm⟩
  exact (Fintype.card_congr (Equiv.ofBijective c hc)).symm.trans Fintype.card_units_int

def immuneCount (n t : ℕ) := Fintype.card {f : BooleanFunction n // Immune t f}
def resilientCount (n t : ℕ) := Fintype.card {f : BooleanFunction n // Resilient t f}
def exactResCount (n t : ℕ) :=
  Fintype.card {f : BooleanFunction n // Resilient t f ∧ ¬ Resilient (t+1) f}

theorem immune_count (h : 2*n < 3*(t+1)) :
    immuneCount n t = resilientCount n t + 2 := by
  rw [immuneCount,resilientCount,← constant_count n]
  simp only [Fintype.card_subtype]
  rw [← card_union_of_disjoint]
  · congr 1
    ext f
    simp [immune_split h]
  · rw [disjoint_left]
    intro f hr hc
    have he := (mem_filter.mp hr).2 ∅ (by simp)
    rw [constant_spectrum (mem_filter.mp hc).2,ite_eq_left rfl] at he
    exact sgn_ne_zero _ he

theorem exact_res_sub (n t : ℕ) :
    exactResCount n t = resilientCount n t - resilientCount n (t+1) := by
  unfold exactResCount resilientCount
  simp only [Fintype.card_subtype]
  rw [← card_sdiff_of_subset]
  · congr 1
    ext f
    simp
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,fun S hs => (mem_filter.mp hf).2 S (by omega)⟩

end MaximalRelevantVariables.Uniqueness

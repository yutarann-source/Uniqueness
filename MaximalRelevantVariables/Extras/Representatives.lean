module
public import Solution
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset Module Submodule
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Selection relative to a base subspace, implementing the quotient induction by rank differences. -/
theorem relative_representatives (W : ι → Submodule K V) (S : Finset ι) (L : Submodule K V)
    (h : ∀ A ⊆ S, finrank K L + A.card ≤ finrank K (L ⊔ A.sup W : Submodule K V)) :
    ∃ v : ι → V, (∀ i ∈ S, v i ∈ W i) ∧
      finrank K (L ⊔ S.sup (fun i => K ∙ v i) : Submodule K V) = finrank K L + S.card := by
  classical
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · subst S; exact ⟨fun _ => 0,by simp,by rw [Finset.sup_empty,sup_bot_eq,card_empty,Nat.add_zero]⟩
    have step : ∃ (A : Finset ι) (v : ι → V), A.Nonempty ∧ A ⊆ S ∧
        (∀ i ∈ A, v i ∈ W i) ∧
        let M := L ⊔ A.sup (fun i => K ∙ v i)
        finrank K M = finrank K L + A.card ∧
        ∀ B ⊆ S \ A, finrank K M + B.card ≤ finrank K (M ⊔ B.sup W : Submodule K V) := by
      by_cases tight : ∃ A : Finset ι, A.Nonempty ∧ A ⊂ S ∧
          finrank K (L ⊔ A.sup W : Submodule K V) = finrank K L + A.card
      · obtain ⟨A,ha,hA,he⟩ := tight
        obtain ⟨v,hv,hr⟩ := ih A hA L (fun B hb => h B (hb.trans hA.1))
        refine ⟨A,v,ha,hA.1,hv,hr,?_⟩
        intro B hb
        have eq : L ⊔ A.sup (fun i => K ∙ v i) = L ⊔ A.sup W := by
          apply Submodule.eq_of_le_of_finrank_le
          · exact sup_le_sup_left (Finset.sup_mono_fun fun i hi => (span_singleton_le_iff_mem _ _).mpr (hv i hi)) _
          · rw [hr,he]
        have dis : Disjoint A B := disjoint_left.mpr fun i hi hB => (mem_sdiff.mp (hb hB)).2 hi
        have hh := h (A ∪ B) (union_subset hA.1 (hb.trans sdiff_subset))
        rw [card_union_of_disjoint dis,Finset.sup_union,← sup_assoc,← Nat.add_assoc,← he] at hh
        rw [eq]
        exact hh
      obtain ⟨a,ha⟩ := hs
      have nle : ¬ W a ≤ L := by
        intro he
        have e := h {a} (singleton_subset_iff.mpr ha)
        rw [Finset.sup_singleton,sup_eq_left.mpr he,card_singleton] at e
        omega
      obtain ⟨u,hu,hn⟩ := Set.not_subset.mp (show ¬ (W a : Set V) ⊆ L from nle)
      have hr : finrank K (L ⊔ K ∙ u : Submodule K V) = finrank K L + 1 := by
        have hnz : u ≠ 0 := by intro e; exact hn (e.symm ▸ L.zero_mem)
        have hle := finrank_add_le_finrank_add_finrank L (K ∙ u)
        rw [finrank_span_singleton hnz] at hle
        have hlt : L < L ⊔ K ∙ u := lt_of_le_not_ge le_sup_left
          (fun he => hn ((span_singleton_le_iff_mem _ _).mp (le_trans le_sup_right he)))
        exact le_antisymm hle (finrank_lt_finrank_of_lt hlt)
      refine ⟨{a},fun _ => u,singleton_nonempty _,singleton_subset_iff.mpr ha,
        fun i hi => by rw [mem_singleton.mp hi];exact hu,?_,?_⟩
      · rw [Finset.sup_singleton,card_singleton]; exact hr
      intro B hb
      rcases B.eq_empty_or_nonempty with hB|hB
      · subst B;rw [Finset.sup_empty,sup_bot_eq,card_empty,Nat.add_zero]
      have hbS := hb.trans sdiff_subset
      have hbs : B ⊂ S := ⟨hbS,fun he => (mem_sdiff.mp (hb (he ha))).2 (mem_singleton_self _)⟩
      have hlt : finrank K L + B.card < finrank K (L ⊔ B.sup W : Submodule K V) :=
        lt_of_le_of_ne (h B hbS) fun e => tight ⟨B,hB,hbs,e.symm⟩
      rw [Finset.sup_singleton,hr]
      exact le_trans (by omega : finrank K L + 1 + B.card ≤ finrank K (L ⊔ B.sup W : Submodule K V))
        (Submodule.finrank_mono (sup_le_sup_right le_sup_left _))
    obtain ⟨A,u,ha,hA,hu,hr,hh⟩ := step
    have hlt : S \ A ⊂ S := by
      obtain ⟨i,hi⟩ := ha
      exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (hA hi))).2 hi⟩
    obtain ⟨v,hv,he⟩ := ih (S \ A) hlt _ hh
    let w := fun i => if i ∈ A then u i else v i
    refine ⟨w,fun i hi => ?_,?_⟩
    · unfold w
      split
      next h => exact hu i h
      next h => exact hv i (mem_sdiff.mpr ⟨hi,h⟩)
    have h1 : A.sup (fun i => K ∙ w i) = A.sup (fun i => K ∙ u i) :=
      Finset.sup_congr rfl fun i hi => by simp [w,hi]
    have h2 : (S \ A).sup (fun i => K ∙ w i) = (S \ A).sup (fun i => K ∙ v i) :=
      Finset.sup_congr rfl fun i hi => by simp [w,(mem_sdiff.mp hi).2]
    have h3 := Finset.sup_union (s₁ := A) (s₂ := S \ A) (f := fun i => K ∙ w i)
    rw [union_sdiff_of_subset hA,h1,h2] at h3
    rw [h3,← sup_assoc,he,hr,card_sdiff_of_subset hA]
    have := card_le_card hA
    omega

lemma sup_lines (K : Type) [Field K] [Module K V] (v : ι → V) (S : Finset ι) :
    S.sup (fun i => K ∙ v i) = Submodule.span K (Set.range fun i : S => v i) := by
  apply le_antisymm
  · exact Finset.sup_le fun i hi => (span_singleton_le_iff_mem _ _).mpr
      (subset_span (Set.mem_range.mpr ⟨⟨i,hi⟩,rfl⟩))
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (le_sup (f := fun i => K ∙ v i) i.property) (mem_span_singleton_self _)

theorem independent_representatives [Fintype ι] (W : ι → Submodule K V) :
    (∃ v : ι → V, (∀ i, v i ∈ W i) ∧ LinearIndependent K v) ↔
      ∀ S : Finset ι, S.card ≤ finrank K (S.sup W : Submodule K V) := by
  constructor
  · rintro ⟨v,hv,hl⟩ S
    have he := linearIndependent_iff_card_eq_finrank_span.mp (hl.comp
      (fun i : S => i.val) Subtype.val_injective)
    rw [Fintype.card_coe] at he
    rw [he]
    apply Submodule.finrank_mono
    change Submodule.span K (Set.range fun i : S => v i) ≤ S.sup W
    rw [← sup_lines]
    exact Finset.sup_mono_fun fun i _ => (span_singleton_le_iff_mem _ _).mpr (hv i)
  · intro h
    obtain ⟨v,hv,he⟩ := relative_representatives W univ ⊥ (by intro A _;rw [bot_sup_eq];simpa using h A)
    refine ⟨v,fun i => hv i (mem_univ _),linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
    have eq : Set.range (fun i : (univ : Finset ι) => v i) = Set.range v := by
      ext x
      simp
    rw [sup_lines,eq,bot_sup_eq] at he
    simpa [Set.finrank] using he.symm

end MaximalRelevantVariables.Uniqueness



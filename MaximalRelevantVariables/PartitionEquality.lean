module
public import MaximalRelevantVariables.PartitionBound
@[expose] public section
namespace MaximalRelevantVariables
open Finset Module
namespace PartitionBound
open Submodule
variable {K : Type*} [Field K]

/-- Equality case of the representative count in PartitionBound. -/
lemma unique_partner_of_tight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule K (Dual K (ι → K))) (Z : Finset ι)
    (hZ : ∀ a ∈ Z, ∃ b, b ≠ a ∧ ((LinearMap.proj a : Dual K (ι → K)) - LinearMap.proj b) ∈ W)
    (ht : 2 * finrank K W ≤ #Z) :
    ∀ a b c, b ≠ a → c ≠ a →
      ((LinearMap.proj a : Dual K (ι → K)) - LinearMap.proj b) ∈ W →
      ((LinearMap.proj a : Dual K (ι → K)) - LinearMap.proj c) ∈ W → b = c := by
  classical
  let s : Setoid ι :=
    { r := fun a b => ((LinearMap.proj a : Dual K (ι → K)) - LinearMap.proj b) ∈ W
      iseqv := ⟨fun a => by simp, fun h => by simpa using W.neg_mem h,
        fun h h' => by simpa using W.add_mem h h'⟩ }
  let r : ι → ι := fun a => (Quotient.mk s a).out
  have hr (a : ι) : s (r a) a := Quotient.mk_out a
  have hr' {a b : ι} (h : s a b) : r a = r b := congrArg Quotient.out (Quotient.sound h)
  set N := univ.filter fun a => r a ≠ a
  have hli : LinearIndependent K
      fun a : N => ((LinearMap.proj a.1 : Dual K (ι → K)) - LinearMap.proj (r a.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have hne : ∀ b : N, r b.1 ≠ a.1 := by
      intro b hb
      have := (mem_filter.1 a.2).2
      rw [← hb, hr' (hr b.1)] at this
      exact this rfl
    have h := LinearMap.congr_fun hg (Pi.single a.1 1)
    simpa [Pi.single_apply, hne] using h
  have h1 : #N ≤ finrank K W := by
    rw [← Fintype.card_coe N, ← finrank_span_eq_card hli]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simpa using W.neg_mem (hr a.1)
  have h2 : Z ⊆ N ∪ N.image r := by
    intro a ha
    by_cases h : r a = a
    · obtain ⟨b, hba, hab⟩ := hZ a ha
      have hrb : r b = a := (hr' hab).symm.trans h
      refine mem_union_right _ (mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, ?_⟩, hrb⟩)
      rw [hrb]
      exact hba.symm
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have hi : Set.InjOn r (↑N : Set ι) := by
    apply injOn_of_card_image_eq
    have hu := card_le_card h2
    have hd := card_union_le N (N.image r)
    have hl := card_image_le (s := N) (f := r)
    omega
  intro a b c hb hc h1' h2'
  have eb := hr' h1'
  have ec := hr' h2'
  have aux {x y : ι} (h : x ≠ y) (e : r x = r y) : r x = x ∨ r y = y := by
    by_cases hx : r x = x
    · exact .inl hx
    by_cases hy : r y = y
    · exact .inr hy
    exact (h (hi (mem_filter.mpr ⟨mem_univ _,hx⟩) (mem_filter.mpr ⟨mem_univ _,hy⟩) e)).elim
  by_cases ha : r a = a
  · have bn : r b ≠ b := fun he => hb (he.symm.trans (eb.symm.trans ha))
    have cn : r c ≠ c := fun he => hc (he.symm.trans (ec.symm.trans ha))
    exact hi (mem_filter.mpr ⟨mem_univ _,bn⟩) (mem_filter.mpr ⟨mem_univ _,cn⟩) (eb.symm.trans ec)
  · exact ((aux hb.symm eb).resolve_left ha).symm.trans
      ((eb.symm.trans ec).trans ((aux hc.symm ec).resolve_left ha))
end PartitionBound

open PartitionBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma 5B. Each used coordinate has a unique partner across the entire partition. -/
theorem partition_unique_partner {m : ℕ} (A : Fin m → Finset (ι → ℤˣ)) (hA : ∀ j, IsFlat (A j))
    (hdisj : ∀ j l, j ≠ l → Disjoint (A j) (A l)) (hcov : ∀ x, ∃ j, x ∈ A j)
    (ht : (univ.biUnion fun j => eqIdx (A j)).card = 2 * (m - 1)) :
    ∀ a ∈ univ.biUnion (fun j => eqIdx (A j)), ∃! b, b ≠ a ∧ ∃ j, Linked (A j) a b := by
  classical
  let ψ : (ι → ZMod 2) → ι → ℤˣ := fun v i => ofZMod (v i)
  let B : Fin m → Set (ι → ZMod 2) := fun j => {v | ψ v ∈ A j}
  have hlink : ∀ j a b, Linked (A j) a b →
      ((LinearMap.proj a : Dual (ZMod 2) (ι → ZMod 2)) - LinearMap.proj b) ∈
        constDual (ZMod 2) (B j) := by
    intro j a b h x hx y hy
    exact (ofZMod_mul_ofZMod_eq_iff _ _ _ _).1 (h _ hx _ hy)
  have hrank := finrank_sup_add_one_le (K := ZMod 2) univ B ⊥ Set.univ Set.univ_nonempty
    (fun _ w _ _ => Set.mem_univ w) ?_ ?_ ?_
  · have hZ := unique_partner_of_tight (univ.sup fun j => constDual (ZMod 2) (B j))
      (univ.biUnion fun j => eqIdx (A j)) (fun a ha => ?_) (by
      rw [bot_sup_eq, finrank_bot, card_univ, Fintype.card_fin, zero_add] at hrank
      omega)
    · intro a ha
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 ha
      obtain ⟨b,hb,hl⟩ := mem_eqIdx.1 hj
      refine ⟨b,⟨hb,j,hl⟩,?_⟩
      rintro c ⟨hc,i,hi⟩
      exact hZ a c b hc hb
        (Finset.le_sup (f := fun j => constDual (ZMod 2) (B j)) (mem_univ i) (hlink i a c hi))
        (Finset.le_sup (f := fun j => constDual (ZMod 2) (B j)) (mem_univ j) (hlink j a b hl))
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 ha
    obtain ⟨b, hba, hab⟩ := mem_eqIdx.1 hj
    exact ⟨b, hba, Finset.le_sup (f := fun j => constDual (ZMod 2) (B j)) (mem_univ j)
      (hlink j a b hab)⟩
  · intro j _
    refine ⟨?_, fun a ha v hv => ?_⟩
    · obtain ⟨x, hx⟩ := (hA j).1
      choose z hz using exists_ofZMod_eq
      refine ⟨fun i => z (x i), ?_⟩
      have : ψ (fun i => z (x i)) = x := funext fun i => hz (x i)
      simpa [B, this] using hx
    · have hv' : ψ v ∈ hull (A j) := by
        refine mem_hull.2 fun c d hcd x hx => ?_
        have h := hv _ (hlink j c d hcd)
        simp only [LinearMap.sub_apply, LinearMap.proj_apply] at h
        exact ((ofZMod_mul_ofZMod_eq_iff _ _ _ _).2 h).trans (hcd _ ha x hx)
      simpa [B, (hA j).2] using hv'
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun v hi hj => Finset.disjoint_left.1 (hdisj i j hij) hi hj
  · intro v
    simpa [B] using hcov (ψ v)

end MaximalRelevantVariables


#print axioms MaximalRelevantVariables.partition_unique_partner

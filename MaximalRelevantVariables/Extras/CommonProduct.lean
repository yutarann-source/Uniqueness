module
public import Solution
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open MaximalRelevantVariables.L8
variable {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℤˣ) → ℤˣ}
  {c m k : ℕ} {L : Type*} {lab : κ → L}

/-- Extract the common product from a maximal proper binder. -/
lemma common_from_partial {P : Partition f c m} (HL : Labelled P lab)
    {j₁ : Fin m} {y : κ} (hy : y ∈ rel (deriv (P.idx j₁) (toReal f))) (hyU : y ∉ P.U) :
    ∃ a b, Common P a b := by
  set Zs := univ.filter fun z => Iset P y ⊆ Iset P z ∧ z ∉ P.U with hZs
  have hyZ : y ∈ Zs := by simp [hZs, hyU]
  obtain ⟨z, hzZ, hzmax⟩ := Zs.exists_max_image (fun z => (Iset P z).card) ⟨y, hyZ⟩
  simp only [hZs, Finset.mem_filter, Finset.mem_univ, true_and] at hzZ
  obtain ⟨hyz, hzU⟩ := hzZ
  have hj₁ : z ∈ rel (deriv (P.idx j₁) (toReal f)) :=
    (mem_Iset P).mp (hyz ((mem_Iset P).mpr hy))
  obtain ⟨l, hl⟩ : ∃ l, z ∉ rel (deriv (P.idx l) (toReal f)) := by
    by_contra h
    push Not at h
    exact hzU ((mem_U P).mpr h)
  obtain ⟨x₁, hx₁⟩ := A_nonempty P j₁
  obtain ⟨x₂, hx₂⟩ := A_nonempty P l
  have hb₁ : P.bind z x₁ = 1 := bind_eq_one P hj₁ hx₁
  have hb₂ : P.bind z x₂ = 0 := bind_eq_zero P hx₂ hl
  obtain ⟨S, hSne, hS⟩ : ∃ S : Finset κ, S ≠ ∅ ∧ fourier (P.bind z) S ≠ 0 := by
    by_contra h
    push Not at h
    have hc : ∀ x, P.bind z x = fourier (P.bind z) ∅ := by
      intro x
      rw [fourier_expansion (P.bind z) x, Finset.sum_eq_single ∅]
      · rw [chi_empty, mul_one]
      · intro S _ hS
        rw [h S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    have := (hc x₁).trans (hc x₂).symm
    rw [hb₁, hb₂] at this
    norm_num at this
  obtain ⟨σ, hσB, -⟩ := HL.hconst z S hS
  have heven : ∀ j ∈ Iset P z, ∀ t, Even (S ∩ blockOf (P.A j) t).card := by
    intro j hj t
    obtain ⟨x, hx⟩ := A_nonempty P j
    have hzj := (mem_Iset P).mp hj
    refine even_inter_of_chi_const (A' := P.A j) (σ := σ) hx (flipSet_blockOf_mem P j t hx)
      fun w hw => ?_
    exact hσB w (by rw [bind_eq_one P hzj hw]; exact one_ne_zero)
  have hpartner : ∀ u ∈ S, ∀ j ∈ Iset P z, ∃ u' ∈ S, u' ≠ u ∧ Linked (P.A j) u u' := by
    intro u hu j hj
    have he := heven j hj u
    have hmem : u ∈ S ∩ blockOf (P.A j) u := Finset.mem_inter.mpr ⟨hu, mem_blockOf_self _ u⟩
    have h2 : 1 < (S ∩ blockOf (P.A j) u).card := by
      rcases Nat.lt_or_ge 1 (S ∩ blockOf (P.A j) u).card with h | h
      · exact h
      · have h1 : (S ∩ blockOf (P.A j) u).card = 1 :=
          le_antisymm h (Finset.card_pos.mpr ⟨u, hmem⟩)
        rw [h1] at he
        exact absurd he (by decide)
    obtain ⟨u', hu', hne⟩ := Finset.exists_mem_ne h2 u
    obtain ⟨hu'S, hu'B⟩ := Finset.mem_inter.mp hu'
    exact ⟨u', hu'S, hne, mem_blockOf.mp hu'B⟩
  have hsub : ∀ u ∈ S, Iset P z ⊆ Iset P u := by
    intro u hu j hj
    obtain ⟨u', -, hne, hl⟩ := hpartner u hu j hj
    exact (mem_Iset P).mpr (L8.mem_rel_of_linked P j hne.symm hl)
  have hSU : ∀ u ∈ S, u ∈ P.U := by
    intro u hu
    by_contra huU
    have hle := hzmax u (by simp [hZs, huU, hyz.trans (hsub u hu)])
    have heq : Iset P z = Iset P u := Finset.eq_of_subset_of_card_le (hsub u hu) hle
    apply hS
    rw [bind_eq_of_Iset_eq P heq]
    exact fourier_eq_zero_of_flip_inv (bind_flip_self P u) hu
  have hSC : ∀ u ∈ S, u ∈ CI P := by
    intro u hu
    obtain ⟨u', hu'S, hne, hl⟩ := hpartner u hu j₁ ((mem_Iset P).mpr hj₁)
    exact (mem_CI P).mpr ⟨u', HL.common_of_U (hSU u hu) (hSU u' hu'S) hne.symm hl⟩
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hSne
  obtain ⟨v,hv⟩ := (mem_CI P).mp (hSC u hu)
  exact ⟨u,v,hv⟩

lemma common_exists {P : Partition f c m} (HL : Labelled P lab) (hc : 0 < c) :
    ∃ a b, Common P a b := by
  obtain ⟨j,hj⟩ := P.cover (fun _ => 1)
  have he := P.eqCount_eq j
  rw [eqCount_eq_card_compl_reps] at he
  obtain ⟨a,ha⟩ := card_pos.mp (he.symm ▸ hc : 0 < (univ.filter fun i => rep (P.A j) i ≠ i).card)
  have hn := (mem_filter.mp ha).2
  have hl := linked_rep (P.A j) a
  by_cases hu : a ∈ P.U
  · by_cases hv : rep (P.A j) a ∈ P.U
    · exact ⟨_,_,HL.common_of_U hu hv hn.symm hl⟩
    · exact common_from_partial HL (L8.mem_rel_of_linked P j hn hl.symm) hv
  · exact common_from_partial HL (L8.mem_rel_of_linked P j hn.symm hl) hu

variable {cfg : BadConfig k} {P : Partition f cfg.cval (2^cfg.cval)}

def designated (P : Partition f c m) (j : Fin m) :=
  (rel (P.par j)).filter fun p => ∃ a ∈ P.U, rep (P.A j) a = p

theorem common_product (H : Energy.Hyp cfg P lab) (hc : 0 < cfg.cval) :
    (∃! S : Finset κ, ∃ a b, Common P a b ∧ S = {a,b}) ∧
    ∀ j, badG (k+1) - 2 ≤ (designated P j).card ∧ (designated P j).card ≤ P.G j := by
  obtain ⟨a,b,h⟩ := common_exists H.hL hc
  refine ⟨⟨{a,b},⟨a,b,h,rfl⟩,?_⟩,?_⟩
  · rintro S ⟨u,v,huv,rfl⟩
    exact H.common_unique huv h
  intro j
  have sub : ((P.U ∩ X P j) \ CI P).image (rep (P.A j)) ⊆ designated P j := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hx⟩ := mem_inter.mp (mem_sdiff.mp hu).1
    exact mem_filter.mpr ⟨(mem_X P).mp hx,u,hu,rfl⟩
  have h1 := card_le_card sub
  rw [card_image_of_injOn (Energy.injOn_rep_bad H.hL j)] at h1
  have h2 := H.gval_le_UX j
  refine ⟨by omega,card_le_card ?_⟩
  intro p hp
  obtain ⟨hr,u,hu,rfl⟩ := mem_filter.mp hp
  refine mem_sdiff.mpr ⟨hr,fun he => ?_⟩
  have hn := (mem_sdiff.mp (mem_sdiff.mp he).1).2
  have heu : rep (P.A j) u = u := by
    by_contra hne
    exact hn (mem_biUnion.mpr ⟨j,mem_univ _,mem_eqIdx.mpr ⟨u,Ne.symm hne,(linked_rep _ _).symm⟩⟩)
  exact (mem_sdiff.mp he).2 (heu.symm ▸ hu)

end MaximalRelevantVariables.Uniqueness


module
public import Solution
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The extra coordinate plays the role of the constant one before homogenization. -/
structure SignedPartition (ι : Type) (m : ℕ) where
  eqn : Fin m → Option ι → Option ι → ℤˣ → Prop
  distinct : ∀ j a b s, eqn j a b s → a ≠ b
  inhabited : ∀ j, ∃ x : ι → ℤˣ, ∀ a b s, eqn j a b s →
    (Option.elim a (1 : ℤˣ) x) * (Option.elim b (1 : ℤˣ) x) = s
  partitions : ∀ x : ι → ℤˣ, ∃! j, ∀ a b s, eqn j a b s →
    (Option.elim a (1 : ℤˣ) x) * (Option.elim b (1 : ℤˣ) x) = s

variable (P : SignedPartition ι m)

def homogenized (j : Fin m) : Finset (Option ι → ℤˣ) :=
  univ.filter fun z => ∀ a b s, P.eqn j a b s → z a * z b = s

lemma homogenized_mem (j : Fin m) (z : Option ι → ℤˣ) :
    z ∈ homogenized P j ↔ ∀ a b s, P.eqn j a b s → z a * z b = s := by
  simp [homogenized]

lemma homogenized_flat (j : Fin m) : IsFlat (homogenized P j) := by
  obtain ⟨x,hx⟩ := P.inhabited j
  let z : Option ι → ℤˣ := fun a => (Option.elim a (1 : ℤˣ) x)
  have hz : z ∈ homogenized P j := (homogenized_mem P j z).mpr hx
  refine ⟨⟨z,hz⟩,Subset.antisymm ?_ (subset_hull _)⟩
  intro y hy
  apply (homogenized_mem P j y).mpr
  intro a b s h
  have hl : Linked (homogenized P j) a b := fun u hu v hv =>
    ((homogenized_mem P j u).mp hu a b s h).trans ((homogenized_mem P j v).mp hv a b s h).symm
  exact (mem_hull.mp hy a b hl z hz).trans (hx a b s h)

lemma homogenized_partition (z : Option ι → ℤˣ) : ∃! j, z ∈ homogenized P j := by
  let x := fun i => z (some i) * z none
  have he (a : Option ι) : (Option.elim a (1 : ℤˣ) x) = z a * z none := by
    cases a <;> simp [x,Int.units_mul_self]
  have h := P.partitions x
  simp_rw [he, mul_mul_mul_comm (z _) (z none) (z _) (z none),Int.units_mul_self,mul_one] at h
  simpa only [homogenized_mem] using h

def usedPairs : Finset (Finset (Option ι)) :=
  univ.filter fun S => ∃ j a b s, P.eqn j a b s ∧ S = {a,b}

def physicalUsed : Finset (Option ι) := ((usedPairs P).biUnion id).erase none

lemma used_pair_at {S} (h : S ∈ usedPairs P) {a} (ha : a ∈ S) :
    ∃ b, b ≠ a ∧ S = {a,b} ∧ ∃ j, Linked (homogenized P j) a b := by
  obtain ⟨j,i,l,s,e,rfl⟩ := (mem_filter.mp h).2
  have hl : Linked (homogenized P j) i l := fun u hu v hv =>
    ((homogenized_mem P j u).mp hu i l s e).trans ((homogenized_mem P j v).mp hv i l s e).symm
  have hn := P.distinct j i l s e
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨l,hn.symm,rfl,j,hl⟩
  · exact ⟨i,hn,pair_comm _ _,j,hl.symm⟩

theorem signed_partition_bound :
    (physicalUsed P).card ≤ 2*(m-1) ∧
    ((physicalUsed P).card = 2*(m-1) →
      (usedPairs P).card = m-1 ∧ (↑(usedPairs P) : Set (Finset (Option ι))).PairwiseDisjoint id ∧
      ∀ S ∈ usedPairs P, S.card = 2 ∧ none ∉ S) := by
  let A := homogenized P
  have hd : ∀ j l, j ≠ l → Disjoint (A j) (A l) := fun j l h =>
    disjoint_left.mpr fun z hj hl => h ((homogenized_partition P z).unique hj hl)
  have hc : ∀ z, ∃ j, z ∈ A j := fun z => (homogenized_partition P z).exists
  have hb := card_biUnion_eqIdx_le A (homogenized_flat P) hd hc
  have hs : (usedPairs P).biUnion id ⊆ univ.biUnion (fun j => eqIdx (A j)) := by
    intro a ha
    obtain ⟨S,hS,h⟩ := mem_biUnion.mp ha
    obtain ⟨b,hb',_,j,hj⟩ := used_pair_at P hS h
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_eqIdx.mpr ⟨b,hb',hj⟩⟩
  have hu := (card_le_card hs).trans hb
  have hp : (physicalUsed P).card ≤ ((usedPairs P).biUnion id).card := card_le_card (erase_subset _ _)
  refine ⟨hp.trans hu,fun ht => ?_⟩
  have ht' := le_antisymm hb (ht ▸ hp.trans (card_le_card hs))
  have he : physicalUsed P = (usedPairs P).biUnion id :=
    eq_of_subset_of_card_le (erase_subset _ _) (hu.trans ht.ge)
  have hd' : (↑(usedPairs P) : Set (Finset (Option ι))).PairwiseDisjoint id := by
    intro S hS T hT hn
    refine disjoint_left.mpr fun a ha ha' => ?_
    obtain ⟨b,hb',es,hl⟩ := used_pair_at P hS ha
    obtain ⟨d,hdd,et,hm⟩ := used_pair_at P hT ha'
    have hmem := hs (mem_biUnion.mpr ⟨S,hS,ha⟩)
    have h := (partition_unique_partner A (homogenized_flat P) hd hc ht' a hmem).unique
      (show b ≠ a ∧ ∃ j, Linked (A j) a b from ⟨hb',hl⟩)
      (show d ≠ a ∧ ∃ j, Linked (A j) a d from ⟨hdd,hm⟩)
    exact hn (by rw [es,et,h])
  have two (S) (hS : S ∈ usedPairs P) : S.card = 2 := by
    obtain ⟨j,i,l,s,e,rfl⟩ := (mem_filter.mp hS).2
    exact card_pair (P.distinct j i l s e)
  refine ⟨?_,hd',fun S hS => ⟨two S hS,fun hn => ?_⟩⟩
  · have h : ((usedPairs P).biUnion id).card = ∑ S ∈ usedPairs P, S.card := card_biUnion hd'
    rw [← he,ht,sum_congr rfl two,sum_const,smul_eq_mul] at h
    omega
  · have hn' : none ∈ (usedPairs P).biUnion id := mem_biUnion.mpr ⟨S,hS,hn⟩
    rw [← he] at hn'
    exact (mem_erase.mp hn').1 rfl

/-- Tightness removes all pins. In the original cube each equation now fixes
the product of one of the globally disjoint pairs. -/
theorem tight_physical_equations (ht : (physicalUsed P).card = 2*(m-1))
    (j : Fin m) (x : ι → ℤˣ) :
    (∀ a b s, P.eqn j a b s → Option.elim a (1 : ℤˣ) x * Option.elim b (1 : ℤˣ) x = s) ↔
    (∀ a b s, {some a,some b} ∈ usedPairs P → P.eqn j (some a) (some b) s →
      x a * x b = s) := by
  constructor
  · exact fun h a b s _ e => h (some a) (some b) s e
  intro h a b s e
  have hm : {a,b} ∈ usedPairs P := mem_filter.mpr ⟨mem_univ _,j,a,b,s,e,rfl⟩
  have hn := (((signed_partition_bound P).2 ht).2.2 _ hm).2
  cases a <;> cases b
  · exact (hn (by simp)).elim
  · exact (hn (by simp)).elim
  · exact (hn (by simp)).elim
  · exact h _ _ s hm e

end MaximalRelevantVariables.Uniqueness

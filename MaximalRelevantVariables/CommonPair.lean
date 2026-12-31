module
public import MaximalRelevantVariables.Rows
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c m k : ℕ}
  {f : (ι → ℤˣ) → ℤˣ} (P : Partition f c m)

def Edge (S : Finset ι) : Prop :=
  ∃ a b, a ≠ b ∧ S = {a,b} ∧ ∃ j, Linked (P.A j) a b

open Classical in
noncomputable def edges := univ.filter (Edge P)

lemma edge_mem {S : Finset ι} : S ∈ edges P ↔ Edge P S := by simp [edges]

lemma edge_at {S : Finset ι} (hs : S ∈ edges P) {a : ι} (ha : a ∈ S) :
    ∃ b, b ≠ a ∧ S = {a,b} ∧ ∃ j, Linked (P.A j) a b := by
  obtain ⟨i,l,hil,rfl,j,h⟩ := (edge_mem P).mp hs
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨l,hil.symm,rfl,j,h⟩
  · exact ⟨i,hil,pair_comm _ _,j,h.symm⟩

lemma edges_cover : (edges P).biUnion id = P.Z := by
  ext a
  constructor
  · intro h
    obtain ⟨S,hs,ha⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,_,j,hl⟩ := edge_at P hs ha
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_eqIdx.mpr ⟨b,hb,hl⟩⟩
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,hl⟩ := mem_eqIdx.mp hj
    exact mem_biUnion.mpr ⟨{a,b},(edge_mem P).mpr ⟨a,b,hb.symm,rfl,j,hl⟩,by simp⟩

variable (ht : P.Z.card = 2 * (m-1))
include ht

lemma edges_disjoint {S T : Finset ι} (hs : S ∈ edges P) (hu : T ∈ edges P)
    (hne : S ≠ T) : Disjoint S T := by
  refine disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨b,hb',es,hl⟩ := edge_at P hs ha
  obtain ⟨d,hd,et,hm⟩ := edge_at P hu hb
  have haz : a ∈ P.Z := by rw [← edges_cover]; exact mem_biUnion.mpr ⟨S,hs,ha⟩
  have he := (partition_unique_partner P.A P.flat P.pairwiseDisjoint P.cover ht a haz).unique
    (show b ≠ a ∧ ∃ j, Linked (P.A j) a b from ⟨hb',hl⟩)
    (show d ≠ a ∧ ∃ j, Linked (P.A j) a d from ⟨hd,hm⟩)
  exact hne (by rw [es,et,he])

lemma edges_card : (edges P).card = m-1 := by
  have h : ((edges P).biUnion id).card = ∑ S ∈ edges P, S.card :=
    card_biUnion (fun _ hs _ hu hn => edges_disjoint P ht hs hu hn)
  have he (S) (hs : S ∈ edges P) : S.card = 2 := by
    obtain ⟨a,b,hab,rfl,_⟩ := (edge_mem P).mp hs
    exact card_pair hab
  rw [edges_cover,ht,sum_congr rfl he,sum_const,smul_eq_mul] at h
  omega

omit ht in
lemma cell_card (i j : Fin m) : (P.A i).card = (P.A j).card := by
  have he (u) := card_hull_mul (P.flat u).1
  have hi := he i
  have hj := he j
  rw [(P.flat i).2,P.eqCount_eq] at hi
  rw [(P.flat j).2,P.eqCount_eq] at hj
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ c) (hi.trans hj.symm)

def fixed (j : Fin m) (S : Finset ι) : Prop :=
  ∀ x ∈ P.A j, ∀ y ∈ P.A j, chi S x = chi S y

open Classical in
noncomputable def col (j : Fin m) (S : Finset ι) : ℝ :=
  if fixed P j S then chi S (P.flat j).1.choose else 0

omit ht in
lemma fixed_pair (j : Fin m) {a b : ι} (h : a ≠ b) :
    fixed P j {a,b} ↔ Linked (P.A j) a b := by
  have he (x : ι → ℤˣ) : chi {a,b} x = sgn (x a * x b) := by
    rw [chi_eq_mul_erase (mem_insert_self _ _),erase_insert (by simpa using h),chi_singleton,sgn_mul]
  unfold fixed Linked
  simp_rw [he,sgn_injective.eq_iff]

lemma free_flip (j : Fin m) {S : Finset ι} (hs : S ∈ insert ∅ (edges P))
    (hf : ¬fixed P j S) : ∃ a ∈ S, a ∉ eqIdx (P.A j) := by
  rcases mem_insert.mp hs with rfl | he
  · exact (hf (by intros x hx y hy; simp)).elim
  obtain ⟨a,b,hab,rfl,_⟩ := (edge_mem P).mp he
  refine ⟨a,by simp,fun ha => ?_⟩
  obtain ⟨d,hd,hl⟩ := mem_eqIdx.mp ha
  have h' : ({a,d} : Finset ι) ∈ edges P := (edge_mem P).mpr ⟨a,d,hd.symm,rfl,j,hl⟩
  have eq : ({a,b} : Finset ι) = {a,d} := by
    by_contra hn
    exact disjoint_left.mp (edges_disjoint P ht he h' hn) (mem_insert_self _ _) (mem_insert_self _ _)
  exact hf (by rw [eq]; exact (fixed_pair P j hd.symm).mpr hl)

lemma cancel_free (j : Fin m) {S T : Finset ι} (hs : S ∈ insert ∅ (edges P))
    (hu : T ∈ insert ∅ (edges P)) (hne : S ≠ T) (hf : ¬fixed P j S) :
    ∑ x ∈ P.A j, chi S x * chi T x = 0 := by
  obtain ⟨i,hi,hn⟩ := free_flip P ht j hs hf
  have hd : Disjoint S T := by
    rcases mem_insert.mp hs with rfl | hs
    · simp
    rcases mem_insert.mp hu with rfl | hu
    · simp
    exact edges_disjoint P ht hs hu hne
  have inv (x) (hx : x ∈ P.A j) : flip i x ∈ P.A j := by
    have h := flip_mem_hull_iff (P.flat j).1 hn (x := x)
    rw [(P.flat j).2] at h
    exact h.mpr hx
  have h : (∑ x ∈ P.A j, chi S x * chi T x) = ∑ x ∈ P.A j, -(chi S x * chi T x) := by
    refine sum_bij' (fun x _ => flip i x) (fun x _ => flip i x) inv inv
      (fun x _ => flip_flip i x) (fun x _ => flip_flip i x) ?_
    intro x _
    rw [chi_flip_of_mem hi,chi_flip_of_notMem (disjoint_left.mp hd hi),neg_mul,neg_neg]
  rw [sum_neg_distrib] at h
  linarith

lemma cell_product (j : Fin m) {S T : Finset ι} (hs : S ∈ insert ∅ (edges P))
    (hu : T ∈ insert ∅ (edges P)) (hne : S ≠ T) :
    ∑ x ∈ P.A j, chi S x * chi T x = ((P.A j).card : ℝ) * (col P j S * col P j T) := by
  classical
  by_cases h : fixed P j S
  · by_cases g : fixed P j T
    · have he (x) (hx : x ∈ P.A j) : chi S x * chi T x = col P j S * col P j T := by
        unfold col
        rw [ite_eq_left h,ite_eq_left g,h x hx _ (P.flat j).1.choose_spec,
          g x hx _ (P.flat j).1.choose_spec]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    · simp_rw [mul_comm (chi S _) (chi T _)]
      rw [cancel_free P ht j hu hs hne.symm g]
      simp [col,g]
  · rw [cancel_free P ht j hs hu hne h]
    simp [col,h]

lemma pair_orth (u : Fin m) {S T : Finset ι} (hs : S ∈ insert ∅ (edges P))
    (hu : T ∈ insert ∅ (edges P)) (hne : S ≠ T) :
    ∑ j, col P j S * col P j T = 0 := by
  have cov : univ.biUnion P.A = univ := by
    ext x
    simp [P.cover x]
  have h := sum_chi_mul_chi S T
  rw [ite_eq_right hne, ← cov, sum_biUnion (fun i _ j _ he => P.pairwiseDisjoint i j he)] at h
  have he (j) : ∑ x ∈ P.A j, chi S x * chi T x =
      ((P.A u).card : ℝ) * (col P j S * col P j T) := by
    rw [cell_product P ht j hs hu hne,cell_card P j u]
  simp_rw [he] at h
  rw [← mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (card_pos.mpr (P.flat u).1).ne')

theorem common_pair (hm : m = 2^(k+1)) :
    ∃ a b, a ≠ b ∧ ∀ j, Linked (P.A j) a b := by
  classical
  let I := insert (∅ : Finset ι) (edges P)
  let z : ↥I := ⟨∅,mem_insert_self _ _⟩
  let a : Fin m → ↥I → ℝ := fun j i => col P j i.val
  have hm' : 0 < m := by rw [hm];positivity
  let j : Fin m := ⟨0,hm'⟩
  have hc : Fintype.card ↥I = Fintype.card (Fin m) := by
    have hn : (∅ : Finset ι) ∉ edges P := by
      intro h
      obtain ⟨u,v,_,he,_⟩ := (edge_mem P).mp h
      exact notMem_empty u (he.symm ▸ (mem_insert_self u {v}))
    unfold I
    rw [Fintype.card_coe,Fintype.card_fin,card_insert_of_notMem hn,edges_card P ht]
    omega
  have hz (u) : a u z = 1 := by simp [a,z,col,fixed]
  have hs (u) (i : ↥I) (h : a u i ≠ 0) : a u i ^ 2 = 1 := by
    unfold a col at h ⊢
    split at h
    next he => rw [ite_eq_left he,sq,chi_mul_self]
    next => contradiction
  have hn (i : ↥I) : ∃ u, a u i ≠ 0 := by
    rcases i with ⟨S,hS⟩
    rcases mem_insert.mp hS with rfl | he
    · exact ⟨j,by change a j z ≠ 0;rw [hz];norm_num⟩
    obtain ⟨b,d,hbd,rfl,u,hu⟩ := (edge_mem P).mp he
    refine ⟨u,?_⟩
    change col P u {b,d} ≠ 0
    rw [col,ite_eq_left ((fixed_pair P u hbd).mpr hu)]
    intro h0
    have e := chi_mul_self ({b,d} : Finset ι) (P.flat u).1.choose
    rw [h0] at e
    norm_num at e
  obtain ⟨i,hi,hall⟩ := column_at_row a z k hc (by simpa using hm) hz hs hn
    (fun l r h => pair_orth P ht j l.property r.property (fun e => h (Subtype.ext e))) j
  have he : i.val ∈ edges P := (mem_insert.mp i.property).resolve_left (fun e => hi (Subtype.ext e))
  obtain ⟨b,d,hbd,eq,_⟩ := (edge_mem P).mp he
  refine ⟨b,d,hbd,fun u => (fixed_pair P u hbd).mp ?_⟩
  rw [← eq]
  by_contra hf
  exact hall u (by simp [a,col,hf])

end MaximalRelevantVariables.Uniqueness
#print axioms MaximalRelevantVariables.Uniqueness.common_pair

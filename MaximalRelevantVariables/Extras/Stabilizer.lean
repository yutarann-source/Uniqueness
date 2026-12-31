module
public import Labeled
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {n k : ℕ}

abbrev SignedLabels (ι κ : Type) := (ι ≃ κ) × (ι → ℤˣ)

def relabel {ι κ : Type} (p : SignedLabels ι κ) (x : κ → ℤˣ) : ι → ℤˣ :=
  fun i => p.2 i * x (p.1 i)

def stabilizerSize {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℤˣ) :=
  Fintype.card {p : SignedLabels ι ι // ∀ x, f (relabel p x) = f x}

def labelChange {ι κ : Type} (p : SignedLabels ι κ) :
    SignedLabels ι ι ≃ SignedLabels ι κ where
  toFun q := (q.1.trans p.1,fun i => q.2 i * p.2 (q.1 i))
  invFun r := (r.1.trans p.1.symm,fun i => r.2 i * p.2 (p.1.symm (r.1 i)))
  left_inv q := by
    apply Prod.ext
    · ext i; simp
    · funext i; simp [mul_assoc,Int.units_mul_self]
  right_inv r := by
    apply Prod.ext
    · ext i; simp
    · funext i; simp [mul_assoc,Int.units_mul_self]

lemma relabel_onto {ι κ : Type} (p : SignedLabels ι κ) : Function.Surjective (relabel p) := by
  intro x
  refine ⟨fun i => p.2 (p.1.symm i) * x (p.1.symm i),?_⟩
  funext i
  simp [relabel,← mul_assoc,Int.units_mul_self]

lemma stabilizer_fiber {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : (ι → ℤˣ) → ℤˣ) (p : SignedLabels ι κ) :
    Fintype.card {r : SignedLabels ι κ // ∀ x, f (relabel r x) = f (relabel p x)} =
      stabilizerSize f := by
  have he (q : SignedLabels ι ι) :
      (∀ x, f (relabel (labelChange p q) x) = f (relabel p x)) ↔
      (∀ y, f (relabel q y) = f y) := by
    have hc (x) : relabel (labelChange p q) x = relabel q (relabel p x) := by
      funext i
      simp [relabel,labelChange,mul_assoc]
    simp_rw [hc]
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := relabel_onto p y
      exact h x
    · exact fun h x => h _
  exact (Fintype.card_congr (Equiv.subtypeEquiv (labelChange p) (fun q => (he q).symm))).symm

lemma label_orbit (k : ℕ) :
    labeled (k+2) * stabilizerSize (tree (k+1)).eval =
      (R (k+2)).factorial * 2^(R (k+2)) := by
  let I := (tree (k+1)).Index
  let n := R (k+2)
  have hc : Fintype.card I = n := by
    have h := exact_size (k+2) (by omega)
    rw [show k+2-1=k+1 by omega] at h
    unfold I n
    have := tree_size (k+1)
    omega
  let F := (tree (k+1)).eval
  have can (p : SignedLabels I (Fin n)) :
      Canonical (fun x => F (relabel p x)) (k+2) :=
    ⟨p.1.toEmbedding,p.2,fun _ => rfl⟩
  let L : SignedLabels I (Fin n) → FullCube (k+2) n := fun p =>
    ⟨⟨fun x => F (relabel p x),(degree_le_iff _ _).mp ((can p).exact_degree (by omega)).le⟩,
      by
        apply eq_univ_of_card
        exact (canon_size (can p) (by omega)).trans (Fintype.card_fin n).symm⟩
  have fiber (f : FullCube (k+2) n) :
      Fintype.card {p // L p = f} = stabilizerSize F := by
    have h := bounded_canon f.val (by omega) (by rw [f.property,card_univ,Fintype.card_fin])
    obtain ⟨e,s,he⟩ := h
    change I ↪ Fin n at e
    change I → ℤˣ at s
    let p : SignedLabels I (Fin n) :=
      (Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨e.injective,hc.trans (Fintype.card_fin n).symm⟩),s)
    rw [← stabilizer_fiber F p]
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro r
    change L r = f ↔ ∀ x, F (relabel r x) = F (relabel p x)
    constructor
    · intro h x
      exact (congrArg (fun z : FullCube (k+2) n => z.val.val x) h).trans (he x)
    · intro h
      exact Subtype.ext (Subtype.ext (funext fun x => (h x).trans (he x).symm))
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv L)
  rw [Fintype.card_sigma] at h
  simp_rw [fiber] at h
  rw [sum_const,card_univ,smul_eq_mul] at h
  change _ = Fintype.card ((I ≃ Fin n) × (I → ℤˣ)) at h
  rw [Fintype.card_prod,Fintype.card_equiv (Fintype.equivFinOfCardEq hc),
      Fintype.card_fun,Fintype.card_units_int,hc] at h
  exact h

theorem stabilizer_formula (k : ℕ) :
    stabilizerSize (tree (k+1)).eval = 2^(7*2^k-3) := by
  apply Nat.mul_left_cancel (show 0 < labeled (k+2) from top_count_pos (by omega))
  rw [label_orbit]
  have hr := exact_size (k+2) (by omega)
  rw [show k+2-1=k+1 by omega,pow_succ] at hr
  have hp : 0 < (2:ℕ)^k := by positivity
  have hn : 7*2^k-3 = 2^k + (R (k+2)-1) := by omega
  rw [hn,pow_add,← mul_assoc,labeled_formula,
    show 2^(R (k+2)) = (2:ℕ)^(R (k+2)-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

end MaximalRelevantVariables.Uniqueness

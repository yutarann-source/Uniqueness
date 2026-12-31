module
public import Solution
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fullParity (f : (ι → ℤˣ) → ℤˣ) (x : ι → ℤˣ) := f x * ∏ i, x i

omit [DecidableEq ι] in
lemma fullParity_real (f : (ι → ℤˣ) → ℤˣ) :
    toReal (fullParity f) = fun x => toReal f x * chi univ x := by
  funext x
  simp only [toReal,fullParity,sgn_mul]
  congr 1
  generalize (univ : Finset ι) = S
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn]
  | @insert i S hi ih => simp [chi,prod_insert hi,sgn_mul,show sgn (∏ j ∈ S, x j) = ∏ j ∈ S, sgn (x j) from ih]

theorem fullParity_involutive : Function.Involutive (fullParity (ι := ι)) := by
  intro f
  funext x
  apply sgn_injective
  change toReal (fullParity (fullParity f)) x = toReal f x
  simp only [fullParity_real,mul_assoc,chi_mul_self,mul_one]

theorem fullParity_fourier (f : (ι → ℤˣ) → ℤˣ) (T : Finset ι) :
    fourier (toReal (fullParity f)) T = fourier (toReal f) Tᶜ := by
  rw [fullParity_real,fourier_mul_chi]
  congr 1
  ext i
  simp [mem_symmDiff]

theorem fullParity_degree (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (h : d+1 ≤ Fintype.card ι) :
    DegLE (toReal (fullParity f)) d ↔
      ∀ S : Finset ι, S.card ≤ Fintype.card ι - d - 1 → fourier (toReal f) S = 0 := by
  constructor
  · intro hd S hs
    have hh := hd Sᶜ (by rw [card_compl]; omega)
    rwa [fullParity_fourier,compl_compl] at hh
  · intro hv S hs
    rw [fullParity_fourier]
    apply hv
    rw [card_compl]
    omega

def parityEquiv (d : ℕ) (h : d+1 ≤ Fintype.card ι) :
    {f : (ι → ℤˣ) → ℤˣ // DegLE (toReal f) d} ≃
    {f : (ι → ℤˣ) → ℤˣ // ∀ S : Finset ι, S.card ≤ Fintype.card ι - d - 1 →
      fourier (toReal f) S = 0} where
  toFun f := ⟨fullParity f.val, (fullParity_degree _ h).mp (by
    rw [fullParity_involutive f.val]
    exact f.property)⟩
  invFun f := ⟨fullParity f.val, (fullParity_degree _ h).mpr f.property⟩
  left_inv f := Subtype.ext (fullParity_involutive f.val)
  right_inv f := Subtype.ext (fullParity_involutive f.val)

theorem fullParity_irrelevant (f : (ι → ℤˣ) → ℤˣ) (i : ι) :
    i ∉ relSet (fullParity f) ↔ ∀ x, f (flip i x) = -f x := by
  rw [mem_relSet]
  unfold IsRel
  push Not
  apply forall_congr'
  intro x
  rw [← sgn_injective.eq_iff, ← sgn_injective.eq_iff (a := f (flip i x))]
  change toReal (fullParity f) (flip i x) = toReal (fullParity f) x ↔ _
  simp only [fullParity_real]
  rw [chi_flip_of_mem (mem_univ i),sgn_neg,mul_neg,neg_eq_iff_eq_neg,
    ← neg_mul,mul_left_inj' (chi_ne_zero univ x)]
  rfl

end MaximalRelevantVariables.Uniqueness
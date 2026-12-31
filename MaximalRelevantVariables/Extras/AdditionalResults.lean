module
public import FixedPath
public import MaximalRelevantVariables.Section6
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem TraceSpec.zero_iff {T : (ι → ℤˣ) → ℤˣ} {D : Finset ι} {z : NodeTrace ι}
    {d t : ℕ} {H : (ι → ℤˣ) → ℝ} (h : TraceSpec T D z d t H) :
    (∀ x, H x = 0) ↔ t = 0 := by
  constructor
  · intro hz
    obtain ⟨G,hG,ht,hq⟩ := h.flat
    have hu : G = univ := by
      apply eq_univ_of_forall
      intro x
      by_contra hn
      have hs := h.square x
      simp [hz,hq,hn] at hs
    have hc := card_hull_mul hG.1
    rw [hG.2,ht,hu,card_univ,card_cube] at hc
    have hp : (2:ℕ)^t = 1 := Nat.eq_of_mul_eq_mul_left (by positivity) (hc.trans (mul_one _).symm)
    exact Nat.eq_zero_of_le_zero (by by_contra! hpos; exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hpos.ne').ne hp.symm)
  · intro ht x
    have hl := List.length_eq_zero_iff.mp (h.length.trans ht)
    have hs := h.square x
    simp [traceQ,hl] at hs
    exact hs

theorem dummy_exists (f : (ι → ℤˣ) → ℤˣ) {d : ℕ} (h : DegLE (toReal f) d)
    (hn : R d < Fintype.card ι) : ∃ i, i ∉ relSet f := by
  by_contra! hall
  have hc := card_relSet_le_R f h
  rw [eq_univ_of_forall hall,card_univ] at hc
  exact hn.not_ge hc

theorem quotient_ambiguity (a b ε : ℤˣ) (u v : ℝ) :
    (sgn a - sgn ε * sgn b) * (u + (sgn a + sgn ε * sgn b) * v) =
    (sgn a - sgn ε * sgn b) * u := by
  have hs : (sgn a - sgn ε * sgn b) * (sgn a + sgn ε * sgn b) = 0 := by
    have h := sgn_mul_self (ε*b)
    rw [sgn_mul] at h
    nlinarith [sgn_mul_self a]
  rw [mul_add,← mul_assoc,hs,zero_mul,add_zero]

namespace FourCycle

def edges (a b u v : Fin 4) : Finset (Finset (Fin 4)) :=
  {{a,u},{b,u},{a,v},{b,v}}

def cycles := ({edges 0 1 2 3,edges 0 2 1 3,edges 0 3 1 2} : Finset _)

theorem three : cycles.card = 3 := by decide

set_option maxHeartbeats 1600000 in
theorem exhaustive : ∀ a b u v : Fin 4, a ≠ b → a ≠ u → a ≠ v → b ≠ u → b ≠ v → u ≠ v →
    edges a b u v ∈ cycles ∧ (edges a b u v).card = 4 := by decide

/-- Vertex signs in the order a,b,u,v. -/
theorem realizable (p q r s : ℤˣ) :
    (∃ a b u v : ℤˣ, p = a*u ∧ q = b*u ∧ r = a*v ∧ s = -(b*v)) ↔ p*q*r*s = -1 := by
  constructor
  · rintro ⟨a,b,u,v,rfl,rfl,rfl,rfl⟩
    calc
      _ = -((a*a)*(b*b)*(u*u)*(v*v)) := by rw [mul_neg]; congr 1; ac_rfl
      _ = -1 := by simp [Int.units_mul_self]
  · intro h
    refine ⟨1,q*p,p,r,by simp,by rw [mul_assoc,Int.units_mul_self,mul_one],by simp,?_⟩
    calc
      s = (p*q*r)*(p*q*r)*s := by rw [Int.units_mul_self,one_mul]
      _ = -(q*p*r) := by rw [mul_assoc,h,mul_neg_one,mul_comm p q]

abbrev assignments := {z : ℤˣ × ℤˣ × ℤˣ × ℤˣ // z.1*z.2.1*z.2.2.1*z.2.2.2 = -1}

def freeSigns : (ℤˣ × ℤˣ × ℤˣ) ≃ assignments where
  toFun := fun ⟨p,q,r⟩ => ⟨(p,q,r,-(p*q*r)),by simp [Int.units_mul_self]⟩
  invFun := fun z => (z.val.1,z.val.2.1,z.val.2.2.1)
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨p,q,r,s⟩,h⟩
    change p*q*r*s = -1 at h
    have he : -(p*q*r) = s := by
      have := congrArg (fun z => p*q*r*z) h
      change p*q*r*(p*q*r*s) = p*q*r*(-1) at this
      rw [← mul_assoc,Int.units_mul_self,one_mul,mul_neg_one] at this
      exact this.symm
    apply Subtype.ext
    change (p,q,r,-(p*q*r)) = (p,q,r,s)
    rw [he]

theorem eight : Fintype.card assignments = 8 := by
  rw [← Fintype.card_congr freeSigns]
  simp [Fintype.card_prod,Fintype.card_units_int]

def expansion (a b u v : Fin 4) (p q r s : ℤˣ) (x : Fin 4 → ℤˣ) :=
  sgn p / 2 * chi {a,u} x + sgn q / 2 * chi {b,u} x +
  sgn r / 2 * chi {a,v} x + sgn s / 2 * chi {b,v} x

theorem coefficients (a b u v : Fin 4) (p q r s : ℤˣ) (S : Finset (Fin 4)) :
    fourier (expansion a b u v p q r s) S =
      (if {a,u} = S then sgn p / 2 else 0) + (if {b,u} = S then sgn q / 2 else 0) +
      (if {a,v} = S then sgn r / 2 else 0) + (if {b,v} = S then sgn s / 2 else 0) := by
  unfold expansion
  simp only [fourier_add,fourier_const_mul,fourier_chi,mul_ite,mul_one,mul_zero]

theorem signed_switch (a b u v : Fin 4) (hau : a ≠ u) (hav : a ≠ v)
    (hbu : b ≠ u) (hbv : b ≠ v) (A B U V : ℤˣ) (x : Fin 4 → ℤˣ) :
    expansion a b u v (A*U) (B*U) (A*V) (-(B*V)) x =
    (sgn (A*x a) + sgn (B*x b))/2 * sgn (U*x u) +
    (sgn (A*x a) - sgn (B*x b))/2 * sgn (V*x v) := by
  simp only [expansion,Sec6.chi_pair hau,Sec6.chi_pair hbu,Sec6.chi_pair hav,
    Sec6.chi_pair hbv,sgn_neg,sgn_mul]
  ring

set_option maxHeartbeats 2400000 in
lemma separated : ∀ a b u v : Fin 4, a ≠ b → a ≠ u → a ≠ v → b ≠ u → b ≠ v → u ≠ v →
    ({a,u} : Finset _) ≠ {b,u} ∧ ({a,u} : Finset _) ≠ {a,v} ∧
    ({a,u} : Finset _) ≠ {b,v} ∧ ({b,u} : Finset _) ≠ {a,v} ∧
    ({b,u} : Finset _) ≠ {b,v} ∧ ({a,v} : Finset _) ≠ {b,v} := by decide

theorem spectrum (a b u v : Fin 4) (hab : a ≠ b) (hau : a ≠ u) (hav : a ≠ v)
    (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v) (p q r s : ℤˣ) (S : Finset (Fin 4)) :
    fourier (expansion a b u v p q r s) S ≠ 0 ↔ S ∈ edges a b u v := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := separated a b u v hab hau hav hbu hbv huv
  rw [coefficients]
  simp only [edges,mem_insert,mem_singleton]
  constructor
  · contrapose!
    rintro ⟨h₇,h₈,h₉,h₁₀⟩
    simp [Ne.symm h₇,Ne.symm h₈,Ne.symm h₉,Ne.symm h₁₀]
  · rintro (rfl|rfl|rfl|rfl) <;>
      simp [h₁,h₂,h₃,h₄,h₅,h₆,h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm,sgn_ne_zero]

end FourCycle
end MaximalRelevantVariables.Uniqueness


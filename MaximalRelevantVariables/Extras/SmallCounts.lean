module
public import CountingPolynomial
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical

theorem relSet_negation {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℤˣ) :
    relSet (-f) = relSet f := by
  ext i
  simp [mem_relSet,IsRel]

theorem degree_negation {n : ℕ} (f : BooleanFunction n) : degree (-f) = degree f := by
  apply le_antisymm
  · rw [degree_le_iff]
    have he : toReal (-f) = fun x => (-1:ℝ) * toReal f x := by
      funext x
      simp [toReal,sgn_neg]
    intro S h
    rw [he,fourier_const_mul,(degree_le_iff f _).mp le_rfl S h,mul_zero]
  · rw [degree_le_iff]
    have he : toReal (-f) = fun x => (-1:ℝ) * toReal f x := by
      funext x
      simp [toReal,sgn_neg]
    intro S h
    have hh := (degree_le_iff (-f) _).mp le_rfl S h
    rw [he,fourier_const_mul] at hh
    simpa using hh

theorem count_empty (d : ℕ) : countA d 0 = 2 := by
  let c : ℤˣ → FullCube d 0 := fun u =>
    ⟨⟨fun _ => u, by
      intro S h
      have hh := card_le_univ S
      rw [Fintype.card_fin] at hh
      omega⟩,by ext i; exact Fin.elim0 i⟩
  have hc : Function.Bijective c := by
    constructor
    · intro u v h
      exact congrArg (fun z : FullCube d 0 => z.val.val (fun _ => 1)) h
    · intro f
      refine ⟨f.val.val (fun _ => 1),Subtype.ext (Subtype.ext ?_)⟩
      funext x
      exact congrArg f.val.val (Subsingleton.elim _ x)
  exact (Fintype.card_congr (Equiv.ofBijective c hc)).symm.trans Fintype.card_units_int

theorem count_one : countA 1 1 = 2 := by
  let c : ℤˣ → FullCube 1 1 := fun u =>
    ⟨⟨dict 0 u,(degree_le_iff _ _).mp ((dict_data 0 u).1.exact_degree le_rfl).le⟩,
      by rw [(dict_data 0 u).2]; decide⟩
  have hc : Function.Bijective c := by
    constructor
    · intro u v h
      have he : u * (1:ℤˣ) = v * 1 := congrArg (fun z : FullCube 1 1 => z.val.val (fun _ => 1)) h
      simpa using he
    · intro f
      have hf : Canonical f.val.val 1 :=
        uniqueness 1 le_rfl _ ((degree_le_iff _ _).mpr f.val.property)
          (by rw [relevantSet_eq_relSet,f.property]; simp)
      obtain ⟨e,s,he⟩ := hf
      let i : (tree 0).Index := ()
      refine ⟨s i,Subtype.ext (Subtype.ext ?_)⟩
      funext x
      change s i * x 0 = f.val.val x
      rw [he]
      change _ = s i * x (e i)
      rw [Subsingleton.elim (e i) 0]
  exact (Fintype.card_congr (Equiv.ofBijective c hc)).symm.trans Fintype.card_units_int

theorem count_linear (n : ℕ) : countB 1 n = 2*n+2 := by
  have hr : R 1 = 1 := by have := exact_size 1 le_rfl; norm_num at this; omega
  rw [exact_count,hr,sum_range_succ,sum_range_succ,count_one,count_empty]
  simp [add_comm]

end MaximalRelevantVariables.Uniqueness

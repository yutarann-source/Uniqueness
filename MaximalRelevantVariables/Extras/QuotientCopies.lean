module
public import Synchronized
public import Occurrence
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (D : (ι → ℤˣ) → ℝ) (e : ι ↪ κ) (s : ι → ℤˣ)

lemma copy_deg {d : ℕ} (h : DegLE D d) : DegLE (fun x => D (sEmb e s x)) d := by
  apply h.comp_of_degLE_chi
  intro S
  simp_rw [chi_sEmb]
  simpa only [card_map] using (degLE_chi (S.map e)).const_mul (chi S s)

lemma copy_fourier (S : Finset ι) :
    fourier (fun x => D (sEmb e s x)) (S.map e) = chi S s * fourier D S := by
  have he := sum_comp_sEmb e s (fun x => D x * chi S x)
  simp_rw [chi_sEmb,← mul_assoc,mul_comm (D _) (chi S s),mul_assoc] at he
  rw [← mul_sum] at he
  unfold fourier
  have hχ := chi_mul_self S s
  field_simp
  linear_combination chi S s * he -
    (∑ w, D (sEmb e s w) * chi (S.map e) w) * 2 ^ Fintype.card ι * hχ

/-- An arbitrary choice of representatives only changes the residual by an
overall sign and a signed embedding. The embedding is specified on all free inputs. -/
theorem quotient_copy (hn : (supp D).Nonempty) :
    let A := hull (supp D)
    let B := hull (supp fun w => D (sEmb e s w))
    ∃ (l : ι ↪ κ) (τ : ι → ℤˣ) (q : ℝ), q^2 = 1 ∧
      (∀ i ∈ reps A, l i = rep B (e i)) ∧
      ∀ w, param B (fun x => D (sEmb e s x)) w = q * param A D (sEmb l τ w) := by
  let A := hull (supp D)
  let B := hull (supp fun w => D (sEmb e s w))
  have hn' := supp_sEmb_nonempty e s hn
  have hA : IsFlat A := isFlat_hull hn
  have hB : IsFlat B := isFlat_hull hn'
  have he : eqCount B = eqCount A := by
    unfold B A
    rw [eqCount_hull hn',eqCount_hull hn,eqCount_supp_sEmb e s hn]
  have hi : Function.Injective (fun i : ↥(reps A) => rep B (e i)) := by
    intro i j hij
    have hl := rep_eq_rep_iff.mp hij
    unfold B at hl
    rw [linked_hull_iff hn',linked_sEmb_iff] at hl
    have ht : Linked A i j := (linked_hull_iff hn).mpr hl
    exact Subtype.ext (by simpa only [mem_reps.mp i.property,mem_reps.mp j.property] using rep_eq_rep_iff.mpr ht)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : ↥(reps A) => e i)
    _ (e.injective.comp Subtype.val_injective) hi
  let l := e.trans π.toEmbedding
  let τ := fun i => s i * relSign B (e i)
  have hl (i) (hi : i ∈ reps A) : l i = rep B (e i) := hπ ⟨i,hi⟩
  have hu : ∃ q : ℝ, q^2 = 1 ∧ ∀ w, uFlat A (sEmb e s w) = q * uFlat B w := by
    have hd := copy_deg (uFlat A) e s (degLE_uFlat A)
    rw [← he] at hd
    have hs (w) : uFlat A (sEmb e s w)^2 = if w ∈ B then 1 else 0 := by
      rw [uFlat_sq hA]
      simp [B,hull_supp_sEmb,A]
    rcases eq_uFlat_of_sq hB hd hs with h|h
    · exact ⟨1,by norm_num,fun w => by rw [h,one_mul]⟩
    · exact ⟨-1,by norm_num,fun w => by rw [h,neg_one_mul]⟩
  obtain ⟨q,hq,hu⟩ := hu
  refine ⟨l,τ,q,hq,hl,fun w => ?_⟩
  have hp : param A D (sEmb e s (lift B w)) = param A D (sEmb l τ w) := by
    apply dependsOn_param
    intro i hi
    simp only [sEmb,lift,τ,hl i hi,mul_assoc]
  have hd : ∀ x, x ∉ A → D x = 0 := fun x hx => by
    by_contra h
    exact hx (subset_hull _ (mem_supp.mpr h))
  have hsq := uFlat_sq hB (lift B w)
  rw [ite_eq_left (lift_mem hB w)] at hsq
  change D (sEmb e s (lift B w)) * uFlat B (lift B w) = q * param A D (sEmb l τ w)
  rw [eq_uFlat_mul_param hA hd,hu,hp]
  linear_combination q * param A D (sEmb l τ w) * hsq

lemma copy_degree_iff (d : ℕ) :
    DegLE (fun x => D (sEmb e s x)) d ↔ DegLE D d := by
  refine ⟨fun h S hs => ?_,copy_deg D e s⟩
  have he := copy_fourier D e s S
  rw [h _ (by rwa [card_map])] at he
  exact (mul_eq_zero.mp he.symm).resolve_left fun hz => by
    have := chi_mul_self S s
    rw [hz] at this
    norm_num at this

lemma copy_equations (hn : (supp D).Nonempty) :
    eqIdx (hull (supp fun w => D (sEmb e s w))) = (eqIdx (hull (supp D))).map e := by
  have hw := supp_sEmb_nonempty e s hn
  rw [eqIdx_hull hw,eqIdx_hull hn]
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,hl⟩ := mem_eqIdx.mp ha
    have hu := mem_rel_of_linked hb.symm hl hw
    have hv := mem_rel_of_linked hb hl.symm hw
    rw [rel_comp_sEmb] at hu hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    exact mem_map.mpr ⟨i,mem_eqIdx.mpr ⟨j,fun h => hb (congrArg e h),
      (linked_sEmb_iff e s D i j).mp hl⟩,rfl⟩
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,hl⟩ := mem_eqIdx.mp hi
    exact mem_eqIdx.mpr ⟨e j,e.injective.ne hj,(linked_sEmb_iff e s D i j).mpr hl⟩

/-- Coarsen the auxiliary block labels to the manuscript convention.
None marks the distinguished coordinates and some ∅ the singleton blocks. -/
def paperLabel (J : Finset κ) (lab : κ → Finset ι) (j : κ) :=
  if j ∈ J then none else some (if 1 < (lab j).card then lab j else ∅)

lemma reference_labels {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → Finset ι}
    {I : ℝ} {r c : ℕ} (h : Tracked D (blockOf (supp D)) I r c f J lab)
    {j : κ} (hj : j ∈ J) :
    (∀ i ∈ J, paperLabel J lab i = none ∧ i ∉ rel (deriv j (toReal f))) ∧
    ∃ (ρ : ι ↪ κ) (σ : ι → ℤˣ),
      deriv j (toReal f) = (fun x => D (sEmb ρ σ x)) ∧
      rel (deriv j (toReal f)) = (rel D).map ρ ∧
      ∀ i ∈ rel D, paperLabel J lab (ρ i) =
        some (if 1 < (blockOf (supp D) i).card then blockOf (supp D) i else ∅) := by
  obtain ⟨ρ,σ,hd,hl⟩ := h.copies j hj
  have he : rel (deriv j (toReal f)) = (rel D).map ρ := by rw [hd,rel_comp_sEmb]
  refine ⟨fun i hi => ⟨by simp [paperLabel,hi],h.notMem_rel i hi j hj⟩,ρ,σ,hd,he,?_⟩
  intro i hi
  have hn : ρ i ∉ J := fun hm => h.notMem_rel _ hm j hj (by rw [he];exact mem_map_of_mem ρ hi)
  simp [paperLabel,hn,hl i hi]

variable {k : ℕ} (cfg : BadConfig k) {f : (κ → ℤˣ) → ℤˣ}
    {P : Partition f cfg.cval (2^cfg.cval)} {lab : κ → Finset (Fin cfg.n)}

/-- All residuals, on the very partition selected by overlap optimization. -/
theorem residual_parameters (H : Energy.Hyp cfg P lab)
    {J : Finset κ} (h : Tracked cfg.deriv1 (blockOf cfg.derivSupp)
      (infl cfg.f cfg.i) (rel cfg.deriv1).card cfg.cval f J lab)
    (hj : ∀ j, P.idx j ∈ J) (j : Fin (2^cfg.cval)) :
    (rel (P.par j)).card = cfg.hval ∧
    (∀ t, DegLE (P.par j) t ↔ cfg.sval ≤ t) ∧
    cfg.rval * 2 ^ Fintype.card κ = 2 ^ cfg.sval * ∑ x, P.par j x ^ 2 ∧
    ∃ (ρ : Fin cfg.n ↪ κ) (σ : Fin cfg.n → ℤˣ),
      deriv (P.idx j) (toReal f) = (fun x => cfg.deriv1 (sEmb ρ σ x)) ∧
      eqIdx (P.A j) = (eqIdx cfg.Aset).map ρ ∧
      ∀ i ∈ rel cfg.deriv1, j ∈ L8.Iset P (ρ i) := by
  obtain ⟨ρ,σ,hd,_⟩ := h.copies _ (hj j)
  have hn : (supp cfg.deriv1).Nonempty := cfg.derivSupp_nonempty
  have ha := P.eq_hull j
  rw [hd] at ha
  have hp : P.par j = param (P.A j) (fun x => cfg.deriv1 (sEmb ρ σ x)) := by
    rw [Partition.par,hd]
  obtain ⟨l,τ,q,hq,_,he⟩ := quotient_copy cfg.deriv1 ρ σ hn
  have hfun : P.par j = fun x => q * cfg.Pfun (sEmb l τ x) := by
    rw [hp,ha]
    exact funext he
  have hne : q ≠ 0 := by intro hz; rw [hz] at hq; norm_num at hq
  refine ⟨?_,?_,H.rval_mul j,ρ,σ,hd,?_,?_⟩
  · have hh : rel (P.par j) = rel (fun x => cfg.Pfun (sEmb l τ x)) := by
      ext a
      simp only [mem_rel,hfun,ne_eq,mul_right_inj' hne]
    rw [hh,rel_comp_sEmb,card_map]
    rfl
  · intro t
    rw [← quotient_exact cfg t,← copy_degree_iff cfg.Pfun l τ t,hfun]
    exact ⟨fun hd => ((hd.const_mul q).congr fun x => by rw [← mul_assoc,← sq,hq,one_mul]),
      fun hd => hd.const_mul q⟩
  · rw [ha]
    exact copy_equations cfg.deriv1 ρ σ hn
  · intro i hi
    rw [L8.mem_Iset,hd,rel_comp_sEmb]
    exact mem_map_of_mem ρ hi

/-- Simultaneous witness for Lemmas 4 and 7 and all three residual parameters.
The only induction input is uniqueness at smaller positive degrees. -/
theorem optimized_copies (hS : FirstFailure k) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (g : (κ → ℤˣ) → ℤˣ)
      (A : Partition g cfg.cval (2^cfg.cval)) (lab : κ → Finset (Fin cfg.n))
      (J : Finset κ),
      Energy.Hyp cfg A lab ∧
      Tracked cfg.deriv1 (blockOf cfg.derivSupp) (infl cfg.f cfg.i)
        (rel cfg.deriv1).card cfg.cval g J lab ∧
      (∀ j, A.idx j ∈ J) ∧
      ∀ j, (rel (A.par j)).card = cfg.hval ∧
        (∀ t, DegLE (A.par j) t ↔ cfg.sval ≤ t) ∧
        cfg.rval * 2 ^ Fintype.card κ = 2 ^ cfg.sval * ∑ x, A.par j x ^ 2 := by
  have hb : Bad (k+1) cfg.f := ⟨⟨cfg.deg,cfg.card_rel⟩,cfg.noncanonical⟩
  obtain ⟨κ,_,_,g,A,l,hg,⟨J,H,hj⟩,hi,hr,hl,hl',hc⟩ :=
    synchronized_partition hb (inverse_of_induction hS.ih) cfg.irel
  have he : Energy.Hyp cfg A l := ⟨hS,hg,hi,hr,⟨hl,hl',hc⟩⟩
  refine ⟨κ,_,_,g,A,l,J,he,H,hj,fun j => ?_⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := residual_parameters cfg he H hj j
  exact ⟨h₁,h₂,h₃⟩

end MaximalRelevantVariables.Uniqueness


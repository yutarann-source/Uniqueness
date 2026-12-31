module
public import ExactLift
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset

theorem derivative_degree {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → ℤˣ) → ℤˣ} (hf : IsMax (k+1) f) {i : ι} (hi : i ∈ relSet f) :
    ∃ S, fourier (deriv i (toReal f)) S ≠ 0 ∧ S.card = k := by
  obtain ⟨S,hiS,hS,he⟩ := exists_localDeg_eq ((occurs_toReal_iff f i).mpr hi)
  rw [localDeg_eq_of_maximizer hf.1 hf.2 hi] at he
  refine ⟨S.erase i,?_,by rw [card_erase_of_mem hiS,he,Nat.add_sub_cancel]⟩
  rw [fourier_deriv,ite_eq_right (notMem_erase _ _),insert_erase hiS]
  exact hS

theorem quotient_exact {k : ℕ} (cfg : BadConfig k) (t : ℕ) :
    DegLE cfg.Pfun t ↔ cfg.sval ≤ t := by
  have hz : ∀ x, x ∉ cfg.Aset → cfg.deriv1 x = 0 := by
    intro x hx
    by_contra hn
    exact hx (cfg.derivSupp_subset_Aset (mem_supp.mpr hn))
  have he : eqCount cfg.Aset = cfg.cval := eqCount_hull cfg.derivSupp_nonempty
  unfold BadConfig.Pfun
  rw [← degLE_iff_param cfg.isFlat_Aset hz,he]
  have hs := cfg.cval_add_sval
  constructor
  · intro hd
    obtain ⟨S,hS,hk⟩ := derivative_degree (show IsMax (k+1) cfg.f from
      ⟨cfg.deg,cfg.card_rel⟩) cfg.irel
    by_contra! h
    exact hS (hd S (by omega))
  · intro h S hS
    exact cfg.deg.deriv _ S (by omega)

end MaximalRelevantVariables.Uniqueness

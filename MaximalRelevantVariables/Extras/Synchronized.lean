module
public import TrackedPartition
public import MaximalRelevantVariables.Lemma8
/-! Lemma 7, adapted from the numerical proof. The maximum is over B. -/
@[expose] public section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open MaximalRelevantVariables.L7 hiding Opt PotBound IHyp step claim
section Optimal


variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : Type} {I₀ : ℝ} {r₀ c d Q : ℕ}
  {f : (κ → ℤˣ) → ℤˣ} {J : Finset κ} {lab : κ → L} {a b : κ} {R : CopyRule L}

/-- A maximizer with a good family of flats covering the cube, of potential `Q`. -/
def sync_Opt (R : CopyRule L) (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L) :
    Prop :=
  (Bad d f ∧ InverseAt d) ∧ Managed R I₀ r₀ c f J lab ∧ (∀ x, indF f J x = 1) ∧ pot f J = Q

/-- `Q` bounds the potential of every covering good family of a maximizer. -/
def sync_PotBound (R : CopyRule L) (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L),
    (Bad d f ∧ InverseAt d) → Managed R I₀ r₀ c f J lab → (∀ x, indF f J x = 1) → pot f J ≤ Q

/-- The sync_claim of Lemma 7 for the sets of size `< s`, over all families of potential `Q`. -/
def sync_IHyp (R : CopyRule L) (d : ℕ) (I₀ : ℝ) (r₀ c Q : ℕ) (s : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L),
    sync_Opt R d I₀ r₀ c Q f J lab → ∀ (y : κ) (T : Finset κ), T.card < s →
      fourier (bindF f J y) T ≠ 0 → Const f J y T



section WithSetup
variable (H : Setup d I₀ r₀ c f J lab a b)
include H

/-- For a family of maximal potential, both constructions of (7) have maximal potential, and
`u_+ = u_-` at every `y ∉ e` relevant on both sides. -/
lemma sync_opt_dbl (hO : sync_Opt R d I₀ r₀ c Q f J lab) (hQ : sync_PotBound R d I₀ r₀ c Q) :
    (∀ ε : ℤˣ, sync_Opt R d I₀ r₀ c Q (dbl a b ε (onlyOn f a b ε) f)
      (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.elim lab fun v => lab v.1)) ∧
    ∀ {y : κ}, y ≠ a → y ≠ b → y ∉ onlyOn f a b 1 → y ∉ onlyOn f a b (-1) →
      cntIn f J (onlyOn f a b 1) y = cntIn f J (onlyOn f a b (-1)) y := by
  have hfull : ∀ ε : ℤˣ, (Bad d (dbl a b ε (onlyOn f a b ε) f) ∧ InverseAt d) ∧
      Managed R I₀ r₀ c (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.elim lab fun v => lab v.1) ∧
      ∀ w, indF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) w = 1 := fun ε => by
    obtain ⟨j,hj,hlink⟩ := H.link
    obtain ⟨J',hEq,_,h1,h2,_⟩ := tracked_dbl H.hf hO.2.1 H.hI hj H.hab hlink ε rfl
    rw [hEq] at h2
    have hn : (onlyOn f a b ε).Nonempty := by
      obtain ⟨j₀,hj₀,hl⟩ := H.link
      obtain ⟨x,hx⟩ := H.hne hj₀
      have hj := mem_onlyOn_of_side H.hab (x a * x b) (H.hla hj₀) (H.hlb hj₀) (H.hne hj₀)
        (fun y hy => hl y hy x hx)
      have hc := card_onlyOn_eq f H.hf H.hab
      have hp := card_pos.mpr (show (onlyOn f a b (x a * x b)).Nonempty from ⟨_,hj⟩)
      rw [← card_pos]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or (x a * x b) with h | h <;> rw [h] at hp <;> omega
    exact ⟨⟨⟨h1,fun hc => hO.1.1.2 (hO.1.2 f H.hf H.hab ε hn hc)⟩,hO.1.2⟩, h2, H.full_dbl ε hO.2.2.1⟩
  have hle : ∀ ε : ℤˣ, pot (dbl a b ε (onlyOn f a b ε) f)
      (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) ≤ Q := fun ε => by
    obtain ⟨h1, h2, h3⟩ := hfull ε
    exact hQ _ _ _ _ h1 h2 h3
  obtain ⟨hge, hge'⟩ := H.pot_dbl_ge
  have hp := hO.2.2.2
  have h1 := hle 1
  have h2 := hle (-1)
  refine ⟨fun ε => ?_, fun {y} hya hyb hy1 hy2 => ?_⟩
  · have hε : pot (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) = Q := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> omega
    exact ⟨(hfull ε).1, (hfull ε).2.1, (hfull ε).2.2, hε⟩
  · have h := hge' y hya hyb hy1 hy2
    have h1' : (pot (dbl a b 1 (onlyOn f a b 1) f)
        (dblFam J (onlyOn f a b 1) (onlyOn f a b (-1))) : ℤ) ≤ Q := by exact_mod_cast h1
    have h2' : (pot (dbl a b (-1) (onlyOn f a b (-1)) f)
        (dblFam J (onlyOn f a b (-1)) (onlyOn f a b (-(-1)))) : ℤ) ≤ Q := by
      exact_mod_cast h2
    have hp' : (pot f J : ℤ) = Q := by exact_mod_cast hp
    have hsq : ((cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y) ^ 2 ≤ 0 := by
      linarith
    have h0 : (cntIn f J (onlyOn f a b 1) y : ℤ) - cntIn f J (onlyOn f a b (-1)) y = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _))
    omega

/-- The main case `y ∉ e ∪ V_+ ∪ V_-`: `1̂_{B_y}(e) = 0`, hence `1̂_{B_y}(S \ e) = 0`, and on each
side the induction hypothesis for the construction of (7) gives the sign of `w_{S \ e}`. -/
lemma sync_step_main (hO : sync_Opt R d I₀ r₀ c Q f J lab) (hQ : sync_PotBound R d I₀ r₀ c Q) {y : κ}
    {S : Finset κ} (ha : a ∈ S) (hb : b ∈ S) (hya : y ≠ a) (hyb : y ≠ b)
    (hy1 : y ∉ onlyOn f a b 1) (hy2 : y ∉ onlyOn f a b (-1))
    (hS : fourier (bindF f J y) S ≠ 0) (IH : sync_IHyp R d I₀ r₀ c Q S.card) :
    Const f J y S := by
  obtain ⟨T, haT, hbT, hins, hTlt, hchi⟩ := exists_erase_pair H.hab ha hb
  have he : fourier (bindF f J y) {a, b} = 0 :=
    H.fourier_pair_eq_zero ((sync_opt_dbl H hO hQ).2 hya hyb hy1 hy2)
  have hα : ∀ ε : ℤˣ, (2 : ℝ) / 2 ^ Fintype.card κ *
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x =
        fourier (bindF f J y) ∅ := by
    intro ε
    have h := sum_side_mul_chi (bindF f J y) H.hab ε (T := ∅) (Finset.notMem_empty a)
      (Finset.notMem_empty b)
    rw [Finset.insert_empty, he, mul_zero, add_zero] at h
    simpa only [chi_empty, mul_one] using h
  have hβ : ∀ ε : ℤˣ, (2 : ℝ) / 2 ^ Fintype.card κ *
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x * chi T x =
        fourier (bindF f J y) T + sgn ε * fourier (bindF f J y) S := by
    intro ε
    have h := sum_side_mul_chi (bindF f J y) H.hab ε haT hbT
    rwa [hins] at h
  have hprop : ∀ (ε : ℤˣ) (σ : ℝ), (∀ x, x a * x b = ε → bindF f J y x ≠ 0 → chi T x = σ) →
      ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x * chi T x =
        σ * ∑ x ∈ univ.filter (fun x : κ → ℤˣ => x a * x b = ε), bindF f J y x := by
    intro ε σ h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    by_cases hBx : bindF f J y x = 0
    · rw [hBx]
      ring
    · rw [h x hx.2 hBx]
      ring
  have hT0 : fourier (bindF f J y) T = 0 := by
    by_contra hT0
    obtain ⟨σ, hσ, -⟩ := IH κ f J lab hO y T hTlt hT0
    have e1 := hβ 1
    have e2 := hβ (-1)
    rw [hprop 1 σ (fun x _ hx => hσ x hx), mul_left_comm, hα 1, sgn_one, one_mul] at e1
    rw [hprop (-1) σ (fun x _ hx => hσ x hx), mul_left_comm, hα (-1), sgn_neg, sgn_one] at e2
    exact hS (by linarith)
  have hside : ∀ ε : ℤˣ, ∃ σ : ℝ, ∀ x : κ → ℤˣ, x a * x b = ε →
      (bindF f J y x ≠ 0 → chi T x = σ) ∧ (deriv y (toReal f) x ≠ 0 → chi T x = σ) := by
    intro ε
    have hyV : y ∉ onlyOn f a b ε := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact hy1
      · exact hy2
    have hO' := (sync_opt_dbl H hO hQ).1 ε
    have hB' : bindF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.inl y) =
          dbl a b ε (onlyOn f a b ε) (bindF f J y) :=
      funext fun w => H.bindF_dbl ε hya hyb hyV w
    have hD' : deriv (Sum.inl y) (toReal (dbl a b ε (onlyOn f a b ε) f)) =
        dbl a b ε (onlyOn f a b ε) (deriv y (toReal f)) := by
      rw [toReal_dbl, deriv_dbl_inl (toReal f) ε _ hya hyb hyV]
    have hF' : fourier (bindF (dbl a b ε (onlyOn f a b ε) f)
        (dblFam J (onlyOn f a b ε) (onlyOn f a b (-ε))) (Sum.inl y))
          (T.map Function.Embedding.inl) ≠ 0 := by
      rw [hB']
      have hval : fourier (bindF f J y) T +
          sgn ε * fourier (bindF f J y) (insert a (insert b T)) ≠ 0 := by
        rw [hins, hT0, zero_add]
        exact mul_ne_zero (sgn_ne_zero ε) hS
      by_cases hTV : Disjoint T (onlyOn f a b ε)
      · rw [fourier_dbl_of_disjoint (bindF f J y) H.hab ε (notMem_onlyOn_left f a b ε)
          (notMem_onlyOn_right f a b ε) haT hbT hTV]
        exact hval
      · rw [fourier_dbl_of_not_disjoint (bindF f J y) H.hab ε (notMem_onlyOn_left f a b ε)
          (notMem_onlyOn_right f a b ε) haT hbT hTV]
        exact div_ne_zero hval two_ne_zero
    obtain ⟨σ, hσ1, hσ2⟩ := IH _ _ _ _ hO' (Sum.inl y) (T.map Function.Embedding.inl)
      (by rw [Finset.card_map]; exact hTlt) hF'
    refine ⟨σ, fun x hx => ?_⟩
    have hws : (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) (Sum.inl a) *
        (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) (Sum.inl b) = ε := hx
    have hchiw : chi (T.map Function.Embedding.inl)
        (Sum.elim x fun _ => 1 : κ ⊕ onlyOn f a b ε → ℤˣ) = chi T x := by
      rw [← chi_comp_embedding]
      rfl
    constructor
    · intro hBx
      have h := hσ1 (Sum.elim x fun _ => 1) (by rw [hB', dbl_of_mul_eq _ hws]; exact hBx)
      rwa [hchiw] at h
    · intro hDx
      have h := hσ2 (Sum.elim x fun _ => 1) (by rw [hD', dbl_of_mul_eq _ hws]; exact hDx)
      rwa [hchiw] at h
  obtain ⟨σ₁, h₁⟩ := hside 1
  obtain ⟨σ₂, h₂⟩ := hside (-1)
  have e1 := hβ 1
  have e2 := hβ (-1)
  rw [hprop 1 σ₁ (fun x hx hBx => (h₁ x hx).1 hBx), mul_left_comm, hα 1, hT0, sgn_one, one_mul,
    zero_add] at e1
  rw [hprop (-1) σ₂ (fun x hx hBx => (h₂ x hx).1 hBx), mul_left_comm, hα (-1), hT0, sgn_neg,
    sgn_one, zero_add] at e2
  have h0 : fourier (bindF f J y) ∅ ≠ 0 := fun h => hS (by rw [h, mul_zero] at e1; exact e1.symm)
  have hσ : σ₂ = -σ₁ := by
    have h' : (σ₂ + σ₁) * fourier (bindF f J y) ∅ = 0 := by linear_combination e2 + e1
    have h'' := (mul_eq_zero.mp h').resolve_right h0
    linarith
  refine ⟨σ₁, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hchi x]
    rcases Int.units_eq_one_or (x a * x b) with h | h
    · rw [h, sgn_one, one_mul, (h₁ x h).1 hx]
    · rw [h, sgn_neg, sgn_one, (h₂ x h).1 hx, hσ]
      ring
  · rw [hchi x]
    rcases Int.units_eq_one_or (x a * x b) with h | h
    · rw [h, sgn_one, one_mul, (h₁ x h).2 hx]
    · rw [h, sgn_neg, sgn_one, (h₂ x h).2 hx, hσ]
      ring



end WithSetup
/-- The induction sync_step on `|S|`. -/
lemma sync_step (hO : sync_Opt R d I₀ r₀ c Q f J lab) (hI : 0 < I₀) (hQ : sync_PotBound R d I₀ r₀ c Q)
    {y : κ} {S : Finset κ} (hS : fourier (bindF f J y) S ≠ 0)
    (IH : sync_IHyp R d I₀ r₀ c Q S.card) : Const f J y S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, fun x _ => chi_empty x, fun x _ => chi_empty x⟩
  have hsum : ∑ l ∈ J, (if y ∈ rel (deriv l (toReal f)) then (1 : ℝ) else 0) *
      ∑ x ∈ hull (supp (deriv l (toReal f))), chi S x ≠ 0 := by
    rw [← sum_bindF_mul]
    intro h0
    apply hS
    rw [fourier, h0, mul_zero]
  obtain ⟨j₀, hj₀, hj₀S⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hsumS : ∑ x ∈ hull (supp (deriv j₀ (toReal f))), chi S x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hj₀S
    exact hj₀S rfl
  obtain ⟨a, ha, b, hb, hab, hlink⟩ := exists_linked_of_sum_chi hSne hsumS
  have H : Setup d I₀ r₀ c f J lab a b := ⟨hO.1.1.1, hO.2.1.toGood, hI, hab, ⟨j₀, hj₀, hlink⟩⟩
  have hyS : y ∉ S := fun hy => hS (fourier_bindF_eq_zero hO.2.1.toGood hI hO.2.2.1 hy)
  have hya : y ≠ a := fun h => hyS (by rw [h]; exact ha)
  have hyb : y ≠ b := fun h => hyS (by rw [h]; exact hb)
  have IH' : ∀ T : Finset κ, T.card < S.card → fourier (bindF f J y) T ≠ 0 → Const f J y T :=
    fun T hT hT0 => IH κ f J lab hO y T hT hT0
  by_cases hy1 : y ∈ onlyOn f a b 1
  · exact H.step_side ha hb hy1 hS IH'
  by_cases hy2 : y ∈ onlyOn f a b (-1)
  · exact H.step_side ha hb hy2 hS IH'
  exact sync_step_main H hO hQ ha hb hya hyb hy1 hy2 hS IH

/-- The sync_claim of Lemma 7, by induction on `|S|` over all families of maximal potential. -/
theorem sync_claim (hI : 0 < I₀) (hQ : sync_PotBound R d I₀ r₀ c Q) (s : ℕ) :
    sync_IHyp R d I₀ r₀ c Q s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro κ _ _ f J lab hO y T hT hT0
    exact sync_step hO hI hQ hT0 fun κ' _ _ g J' lab' hO' y' T' hT' hT'0 =>
      ih T.card hT κ' g J' lab' hO' y' T' hT' hT'0

end Optimal

theorem maximize_cover {L : Type} (R : CopyRule L) {d r₀ c : ℕ} {I₀ : ℝ}
    (inv : InverseAt d) (hI : 0 < I₀) {κ₁ : Type} [Fintype κ₁] [DecidableEq κ₁]
    {f₁ : (κ₁ → ℤˣ) → ℤˣ} {J₁ : Finset κ₁} {lab₁ : κ₁ → L}
    (hf₁ : Bad d f₁) (hJ₁ : Managed R I₀ r₀ c f₁ J₁ lab₁) (hcov₁ : ∀ x, indF f₁ J₁ x = 1) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
      (P : Partition f c (2 ^ c)) (lab : κ → L) (J : Finset κ),
      Bad d f ∧ Managed R I₀ r₀ c f J lab ∧ (∀ j, P.idx j ∈ J) ∧ (∀ x, indF f J x = 1) ∧
      sync_PotBound R d I₀ r₀ c (pot f J) ∧ L8.Labelled P lab := by
  classical
  -- `Pq q`: some maximizer carries a covering good family of potential `q`
  let Pq : ℕ → Prop := fun q => ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (f : (κ → ℤˣ) → ℤˣ) (J : Finset κ) (lab : κ → L),
    sync_Opt R d I₀ r₀ c q f J lab
  have hPqle : ∀ q, Pq q → q ≤ 2 ^ c * (2 ^ c * r₀) := by
    rintro q ⟨κ, _, _, f, J, lab, -, hJ, -, rfl⟩
    exact pot_le hJ.toGood hI
  have hPq₁ : Pq (pot f₁ J₁) :=
    ⟨κ₁, inferInstance, inferInstance, f₁, J₁, lab₁, ⟨hf₁,inv⟩, hJ₁, hcov₁, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = Nat.findGreatest Pq (2 ^ c * (2 ^ c * r₀)) := ⟨_, rfl⟩
  have hPQ : Pq Q := by
    rw [hQdef]
    exact Nat.findGreatest_spec (hPqle _ hPq₁) hPq₁
  have hQ : sync_PotBound R d I₀ r₀ c Q := by
    intro κ' _ _ g J' lab' hg hJ' hcov'
    rw [hQdef]
    exact Nat.le_findGreatest (pot_le hJ'.toGood hI)
      ⟨κ', inferInstance, inferInstance, g, J', lab', hg, hJ', hcov', rfl⟩
  obtain ⟨κ, _, _, f, J, lab, hO⟩ := hPQ
  have hf := hO.1
  have hJ := hO.2.1.toGood
  have hcov := hO.2.2.1
  have hconst : ∀ y S, fourier (bindF f J y) S ≠ 0 → Const f J y S := fun y S hS =>
    sync_claim hI hQ (S.card + 1) κ f J lab hO y S (Nat.lt_succ_self _) hS
  have hJcard : J.card = 2 ^ c := by
    have h1 := hJ.fourier_empty hI
    have h2 : fourier (indF f J) ∅ = 1 := by
      rw [fourier]
      simp only [chi_empty, mul_one, hcov, Finset.sum_const, Finset.card_univ, card_cube,
        nsmul_eq_mul]
      push_cast
      field_simp
    rw [h2, one_mul] at h1
    exact_mod_cast h1.symm
  let eJ : J ≃ Fin (2 ^ c) := Finset.equivFinOfCardEq hJcard
  have hmemJ : ∀ j, (eJ.symm j).1 ∈ J := fun j => (eJ.symm j).2
  have hneJ : ∀ j, (supp (deriv (eJ.symm j).1 (toReal f))).Nonempty := fun j =>
    hJ.supp_nonempty hI (hmemJ j)
  obtain ⟨P, hPidx, hPA⟩ : ∃ P : Partition f c (2 ^ c),
      (∀ j, P.idx j = (eJ.symm j).1) ∧
        ∀ j, P.A j = hull (supp (deriv (eJ.symm j).1 (toReal f))) :=
    ⟨{ idx := fun j => (eJ.symm j).1
       A := fun j => hull (supp (deriv (eJ.symm j).1 (toReal f)))
       flat := fun j => isFlat_hull (hneJ j)
       eq_hull := fun j => rfl
       idx_rel := fun j =>
         (infl_pos_iff f _).mp (lt_of_lt_of_eq hI (hJ.infl_eq _ (hmemJ j)).symm)
       idx_notMem_eqIdx := fun j => by
         rw [eqIdx_hull (hneJ j), mem_eqIdx]
         rintro ⟨β, hβ, hl⟩
         exact notMem_rel_deriv _ _ (mem_rel_of_linked (Ne.symm hβ) hl (hneJ j))
       pairwiseDisjoint := fun j l hjl => by
         rw [Finset.disjoint_left]
         intro x hxj hxl
         exact hjl (eJ.symm.injective
           (Subtype.ext (flat_unique hJ.le_one (hmemJ j) (hmemJ l) hxj hxl)))
       cover := fun x => by
         obtain ⟨k, hk, hxk⟩ := exists_flat hcov x
         refine ⟨eJ ⟨k, hk⟩, ?_⟩
         show x ∈ hull (supp (deriv (eJ.symm (eJ ⟨k, hk⟩)).1 (toReal f)))
         rw [Equiv.symm_apply_apply]
         exact hxk
       eqCount_eq := fun j => by
         rw [eqCount_hull (hneJ j)]
         exact hJ.eqCount_eq _ (hmemJ j) }, fun _ => rfl, fun _ => rfl⟩
  have hbind : ∀ y, P.bind y = bindF f J y := by
    intro y
    funext x
    obtain ⟨l, hl, hxl⟩ := exists_flat hcov x
    rw [bindF_eq hJ.le_one y hl hxl, Partition.bind]
    by_cases hyl : y ∈ rel (deriv l (toReal f))
    · rw [ite_eq_left hyl]
      refine ite_eq_left ⟨eJ ⟨l, hl⟩, ?_, ?_⟩
      · rw [hPidx, Equiv.symm_apply_apply]
        exact hyl
      · rw [hPA, Equiv.symm_apply_apply]
        exact hxl
    · rw [ite_eq_right hyl]
      refine ite_eq_right ?_
      rintro ⟨j, hyj, hxj⟩
      rw [hPidx] at hyj
      rw [hPA] at hxj
      rw [flat_unique hJ.le_one (hmemJ j) hl hxj hxl] at hyj
      exact hyl hyj
  refine ⟨κ, inferInstance, inferInstance, f, P, lab, J, hf.1, hO.2.1,
    fun j => by rw [hPidx]; exact hmemJ j, hcov, by rw [hO.2.2.2]; exact hQ, ⟨
    fun j α β hαβ hl => by
      rw [hPidx] at hl
      exact hJ.lab_of_linked _ (hmemJ j) α β hαβ hl,
    fun j α hα β hβ hαβ => by
      rw [hPidx] at hα hβ ⊢
      exact hJ.linked_of_lab _ (hmemJ j) α hα β hβ hαβ,
    fun y S hS => ?_⟩⟩
  rw [hbind y] at hS ⊢
  exact hconst y S hS

theorem synchronized_partition {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {f₀ : (ι → ℤˣ) → ℤˣ}
    (hb : Bad d f₀) (inv : InverseAt d) {i₀ : ι}
    (hi₀ : i₀ ∈ relSet f₀) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : (κ → ℤˣ) → ℤˣ)
      (P : Partition f (eqCount (supp (deriv i₀ (toReal f₀))))
        (2 ^ eqCount (supp (deriv i₀ (toReal f₀)))))
      (lab : κ → Finset ι),
      Bad d f ∧ (∃ J, Tracked (deriv i₀ (toReal f₀)) (blockOf (supp (deriv i₀ (toReal f₀)))) (infl f₀ i₀) (rel (deriv i₀ (toReal f₀))).card
        (eqCount (supp (deriv i₀ (toReal f₀)))) f J lab ∧ ∀ j, P.idx j ∈ J) ∧
      (∀ j, infl f (P.idx j) = infl f₀ i₀) ∧
      (∀ j, (rel (deriv (P.idx j) (toReal f))).card = (rel (deriv i₀ (toReal f₀))).card) ∧
      (∀ j α β, α ≠ β → Linked (supp (deriv (P.idx j) (toReal f))) α β → lab α = lab β) ∧
      (∀ j, ∀ α ∈ rel (deriv (P.idx j) (toReal f)), ∀ β ∈ rel (deriv (P.idx j) (toReal f)),
        lab α = lab β → Linked (supp (deriv (P.idx j) (toReal f))) α β) ∧
      (∀ y S, fourier (P.bind y) S ≠ 0 → ∃ σ : ℝ, (∀ x, P.bind y x ≠ 0 → chi S x = σ) ∧
        (∀ x, deriv y (toReal f) x ≠ 0 → chi S x = σ)) := by
  classical
  set c := eqCount (supp (deriv i₀ (toReal f₀))) with hc
  set I₀ := infl f₀ i₀ with hI₀
  set r₀ := (rel (deriv i₀ (toReal f₀))).card with hr₀
  have hI : 0 < I₀ := (infl_pos_iff f₀ i₀).mpr hi₀
  obtain ⟨κ₁, _, _, f₁, P₁, hf₁, _, _, J₁, lab₁, hJ₁, hsub⟩ := tracked_partition (restrictedClass inv) (f₀ := f₀) hb hi₀
  have hcov₁ (x) : indF f₁ J₁ x = 1 := by
    obtain ⟨j,hj⟩ := P₁.cover x
    rw [P₁.eq_hull j] at hj
    refine le_antisymm (hJ₁.le_one x) ?_
    unfold indF
    exact le_trans (le_of_eq (ite_eq_left hj : (if x ∈ hull (supp (deriv (P₁.idx j) (toReal f₁))) then (1:ℝ) else 0) = 1).symm)
      (single_le_sum (f := fun l => if x ∈ hull (supp (deriv l (toReal f₁))) then (1:ℝ) else 0)
        (fun l _ => by split <;> norm_num) (hsub j))
  obtain ⟨κ, _, _, f, P, lab, J, hf, hJ, hsub, _, _, H⟩ :=
    maximize_cover (strictRule _ _) inv hI hf₁ hJ₁ hcov₁
  exact ⟨κ, inferInstance, inferInstance, f, P, lab, hf, ⟨J,hJ,hsub⟩,
    fun j => hJ.infl_eq _ (hsub j), fun j => hJ.card_rel _ (hsub j),
    H.hlab1, H.hlab2, H.hconst⟩

end MaximalRelevantVariables.Uniqueness

module

public import MaximalRelevantVariables.Doubling

@[expose] public section

namespace MaximalRelevantVariables.Uniqueness

/-- A cube with a Boolean function, allowing the coordinate type to change at each step. -/
structure Model where
  Index : Type
  finiteIndex : Fintype Index
  decidableIndex : DecidableEq Index
  eval : (Index → ℤˣ) → ℤˣ

attribute [instance] Model.finiteIndex Model.decidableIndex

def leaf : Model := ⟨Unit, inferInstance, inferInstance, fun x => x ()⟩

def fork (g : Model) : Model :=
  ⟨SwitchIdx g.Index, inferInstance, inferInstance, switch g.eval⟩

/-- Equation (2). The parameter k is the depth, so tree k represents G_(k+1). -/
def tree : ℕ → Model
  | 0 => leaf
  | k + 1 => fork (tree k)

/-- A signed copy on distinct coordinates of the ambient cube. Extra inputs are ignored. -/
def Canonical {n : ℕ} (f : BooleanFunction n) (d : ℕ) : Prop :=
  ∃ (e : (tree (d - 1)).Index ↪ Fin n) (σ : (tree (d - 1)).Index → ℤˣ),
    ∀ x, f x = (tree (d - 1)).eval (fun i => σ i * x (e i))

/-- The assertion of Theorem 1, equation (3), as a proposition. -/
def UniqueAt (d : ℕ) : Prop :=
  ∀ {n : ℕ} (f : BooleanFunction n), degree f ≤ d →
    (relevantSet f).card = 3 * 2 ^ (d - 1) - 2 → Canonical f d

def UniquenessTheorem : Prop := ∀ d : ℕ, 1 ≤ d → UniqueAt d

theorem tree_degree_bound (k : ℕ) : DegLE (toReal (tree k).eval) (k + 1) := by
  induction k with
  | zero =>
    change DegLE (toReal leaf.eval) 1
    have h : DegLE (chi ({()} : Finset Unit)) 1 := by simpa using degLE_chi {()}
    exact h.congr fun x => by simp [leaf, toReal, chi_singleton]
  | succ k ih => exact degLE_switch ih

theorem tree_all_relevant (k : ℕ) : ∀ i, IsRel (tree k).eval i := by
  induction k with
  | zero =>
    change ∀ i : Unit, IsRel (fun x => x ()) i
    rintro ⟨⟩
    exact ⟨fun _ => 1, by simp⟩
  | succ k ih =>
    change ∀ i : SwitchIdx (tree k).Index, IsRel (switch (tree k).eval) i
    rintro ((i | i) | j)
    · exact isRel_switch_xl (ih i)
    · exact isRel_switch_yr (ih i)
    · fin_cases j
      · exact isRel_switch_s _
      · have hn : Nonempty (tree k).Index := by
          cases k with
          | zero => exact ⟨()⟩
          | succ l => exact ⟨Sum.inr 0⟩
        obtain ⟨i⟩ := hn
        obtain ⟨x, hx⟩ := ih i
        exact isRel_switch_t hx

theorem tree_size (k : ℕ) : Fintype.card (tree k).Index + 2 = 3 * 2 ^ k := by
  induction k with
  | zero => change Fintype.card Unit + 2 = 3 * 2 ^ 0; simp
  | succ k ih =>
    change Fintype.card (SwitchIdx (tree k).Index) + 2 = _
    rw [pow_succ]
    simp only [SwitchIdx, Fintype.card_sum, Fintype.card_fin]
    omega

theorem tree_count (k : ℕ) : (relSet (tree k).eval).card = 3 * 2 ^ k - 2 := by
  have he : relSet (tree k).eval = Finset.univ :=
    Finset.eq_univ_of_forall fun i => mem_relSet.mpr (tree_all_relevant k i)
  rw [he, Finset.card_univ]
  have := tree_size k
  omega

end MaximalRelevantVariables.Uniqueness

namespace MaximalRelevantVariables.Uniqueness

/-- An overall output negation can be implemented by negating the root inputs. -/
theorem tree_neg (k : ℕ) : ∃ τ : (tree k).Index → ℤˣ,
    ∀ x, (tree k).eval (fun i => τ i * x i) = -(tree k).eval x := by
  cases k with
  | zero =>
    change ∃ τ : Unit → ℤˣ, ∀ x : Unit → ℤˣ, τ () * x () = -x ()
    exact ⟨fun _ => -1, fun x => by simp⟩
  | succ k =>
    let τ : SwitchIdx (tree k).Index → ℤˣ := Sum.elim (fun _ => 1) (fun _ => -1)
    refine ⟨τ, ?_⟩
    change ∀ x, switch (tree k).eval (fun i => τ i * x i) = -switch (tree k).eval x
    intro x
    simp [switch, τ]
    split <;> rfl

theorem Canonical.neg {n d : ℕ} {f : BooleanFunction n} (hf : Canonical f d) :
    Canonical (fun x => -f x) d := by
  obtain ⟨e, σ, hs⟩ := hf
  obtain ⟨τ, ht⟩ := tree_neg (d - 1)
  refine ⟨e, fun i => τ i * σ i, fun x => ?_⟩
  simp only [hs x, mul_assoc]
  exact (ht (fun i => σ i * x (e i))).symm

end MaximalRelevantVariables.Uniqueness

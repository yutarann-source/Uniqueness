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

/-- Theorem 1, equation (3). Comparator checks the proof in Solution.lean. -/
theorem uniqueness : UniquenessTheorem := by
  sorry

end MaximalRelevantVariables.Uniqueness

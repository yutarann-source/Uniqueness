# Theorem 1

The proof of `MaximalRelevantVariables.Uniqueness.uniqueness` has type `UniquenessTheorem`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Paper | Lean modules | Role |
|---|---|---|
| Theorem 1 | Numerical, Canonical, Extremizers, Construction | Numerical bound, signed embeddings, first failure and converse |
| 4C–4E | Classification, PathDecomposition, PathCell, Transport, FirstPartition | Selector exchange, paths and inversion of doubling for both signs |
| 5 | CommonPair, MinimumFlat, MaskRoot, BadLocalization | First split of 5C and the localization argument |
| 6–9 | BadParameters, BadComparison, BadBinders, BadEnergy, BadHitBase, BadHit | Optimization in the noncanonical class and the shifted recurrence |
| 10 and the numerical cases | BadCount, BadData, BadColumns, TwoCase, BadSmall, BadLarge | Uniform column bound for positive rank, parity and exclusion of all cases |

[Solution.lean](Solution.lean) combines the bounds to exclude a first noncanonical extremizer. The converse is [canonical_extremal](MaximalRelevantVariables/Construction.lean). The proof uses the first split in 5C and an aggregate bound for Lemma 10. The proof uses the uniform bound for all admissible s ≥ 2 and a single estimate in Section 20 including s = 5. The formal counting argument uses a separate count of quotient representatives. It proves the required inequalities for the selected witnesses without identifying the two counts.

## Correspondence with the revised paper

The tree parameter in Lean is the depth. Thus `tree k` represents degree k + 1. The sharp numerical bound is `R d`, and `exact_size` identifies it with the paper's N_d for positive d. The extremal class uses degree at most d, including in the counting statements.

* In 4D the positive orientation uses `canonical_path_decomp`, `path_on_Z` and `positive_inverse_of_classification`. Transport handles both signs and arbitrary finite coordinate types in `inverse_of_classification`. The induction interface in 4E is `inverse_of_induction`.
* Proposition 5C(i) uses `common_pair`. The supplementary proof of 5C(ii) uses BoxCover.recursive_partition and branches_tight.
* Lemma 10 uses the aggregate estimate `uniformAggregate` and the selected witnesses of `section_data`. The quotient representative count and the manuscript's column count play different roles. The Lean proof requires the aggregate inequalities and uses an additional tie-break in the choice of witnesses.
* In BadParameters, `grid` gives integrality of 2^s r and `even_grid` gives evenness. The latter is equivalent to integrality of 2^(s−1) r for positive s. For s = 3, `Constraints.ne_three` excludes k = 4 by the influence inequality. The numerical proof in Solution remains in place.

## Extensions checked by Supplementary

The [supplementary modules](MaximalRelevantVariables/Extras) include AdditionalResults, which proves the four-cycle spectral classification, the zero-depth criterion and the existence of an irrelevant input above the sharp bound.

| Result | Main declarations | Scope |
|---|---|---|
| 5D | `integer_energy_grid` | Integer-valued functions of degree at most s, s positive |
| §§11, 17, 19 | `saved_units`, `grid_rounding`, `exponential_margin` | Local implications under the stated bounds, independent of the original proof path |
| §18 | `Constraints.ne_four_direct` | Alternative proof using two bootstrap steps followed by a direct comparison. The original `Constraints.ne_four` remains in Solution. |
| 23.1 | `extremizer_hitting` | Two coordinates suffice, and every hitting set has at least two elements, for d ≥ 2. `linear_hitting` covers degree one. |
| 23.2 | `pure_iff_sensitivity`, `extremizer_level` | Spectral characterization, homogeneity, exact degree and constant sensitivity. `sensitivity_average` and `extremizer_total` also give total influence. |
| 23.3 | `recognize_root`, `extremizer_roots` | Intrinsic recognition of the unordered pair by influence for d ≥ 3 |
| 23.4 | `lift_bijective`, `exact_count`, `eval_count`, `degree_count` | Bijection for each fixed support, exact binomial sum, rational polynomial, exact degree and leading coefficient A(d,R d)/(R d)! |
| Initial counts | `count_empty`, `count_one`, `count_linear` | Empty support, E₁ = 2 and B₁(n) = 2n + 2. The same file provides `degree_negation` and `relSet_negation`. |
| Parity | `fullParity_degree`, `fullParity_irrelevant`, `parityEquiv`, `parity_count` | Involution, low-level vanishing, coordinate criterion and counting identity for d + 1 ≤ n |

The proof of root recognition pairs inputs by a sign-reversing involution. This computes influences directly. The polynomial proof uses descending factorials and proves positivity of the top count by constructing a full-support canonical tree.

SmallCounts, RootFibers, Enumeration, Leading and Stabilizer extend the count to degree two, the recursive and closed formulas, the explicit leading term, its asymptotics and the stabilizer. Immunity, Resilience, ResilientAsymptotics and Predominance cover the remaining counting applications.

Representatives.independent_representatives gives the subspace rank criterion in both directions. SmallGrid and LargeEstimates supply the additional numerical comparisons. The signed derivative identifications are recorded in TrackedPartition and Synchronized. QuotientCopies derives their consequences.

SignedCell proves the quotient and sharp degree identities with simultaneous pins. SignedLocalization generalizes Lemma 2A. SignedPartition proves Lemma 5B by homogenizing all pins with one extra variable and excluding it in the equality case.

GlobalNode.global_classification extends 4C to a single signed representation with the exact node and child images. FixedPath.fixed_node_decomposition proves 4D for every fixed signed embedding. ConditionalIncidence gives the full expectation identity of Lemma 6.

AffineBinders derives the binder description and exact incidence. CommonProduct counts the designated parameters and proves existence and uniqueness. SpectralColumns covers arbitrary subsets including the empty set and gives both normalized estimates.

## Verification scope

The formalization includes the main theorem, selected supporting statements and counting results. Some proofs differ from those in the paper. The separate Comparator statement is excluded from the solution and the supplementary proof dependencies.

In PaperMaximum, Paper.paperMaximum supplies a single optimum, its index set and all binder conclusions for Lemma 7. Paper.Family uses only the relevant subtype of the reference, an arbitrary output sign, a common singleton label, disjoint coverage via indF and exclusion of distinguished inputs. The equation for a copy forces exactly the mapped relevant support by core_rel, rel_sign and rel_comp_sEmb. The internal tag on a singleton is discarded by projection. Paper.liftFamily preserves the actual function and index set, hence the potential. The arbitrary label type of maximize_cover allows the stricter construction to use the same doubling argument.

The witness in optimized_copies is chosen within the restricted comparison class under the smaller-degree induction hypothesis. The tracked construction uses the shared potential argument to preserve signed derivative identifications without changing the existing main proof. Auxiliary block labels distinguish singletons. The map paperLabel merges these labels and separates the distinguished variables. The exact quotient degree is expressed by the threshold for DegLE. The normalized energy is r = 2^s times the mean square. The counts in the additional spectral estimates allow the empty derivative column set.

The base project uses Lean 4.35.0 and mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. The accompanying [paper](paper/uniqueness.pdf) gives the mathematical statements.

# Uniqueness of extremal Boolean functions

This Lean 4 project proves Theorem 1 of [Uniqueness of Boolean Functions with the Maximal Number of Relevant Variables of Prescribed Real Degree](paper/uniqueness.pdf) by Yuriy Tarannikov.

The default build also checks [Supplementary.lean](MaximalRelevantVariables/Extras/Supplementary.lean), which imports supporting results and the enumeration of extremizers. See [STATUS.md](STATUS.md) for proof details and scope.

## The result

For $d\ge 1$, a Boolean function of real degree at most $d$ with $3\cdot 2^{d-1}-2$ relevant variables is a signed copy of the canonical tree $G_d$.

$$G_1(x)=x,\qquad G_d(a,b,X,Y)=\frac{a+b}{2}G_{d-1}(X)+\frac{a-b}{2}G_{d-1}(Y).$$

The selectors and the two subtrees use disjoint coordinates. The [Lean definitions](MaximalRelevantVariables/Canonical.lean) use integer units for signs and an injection into the ambient cube to allow irrelevant coordinates. The index of `tree` is the depth $d-1$. Degree is computed from the Walsh spectrum. Relevance means that flipping the coordinate changes the function somewhere.

## Verification

With Lean and Lake installed, run

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) is the statement for Comparator. Its single `sorry` marks the target. [Solution.lean](Solution.lean) and its imports are independent of Challenge. Use the proof in a separate file as follows.

```lean
import Solution
open MaximalRelevantVariables.Uniqueness

example : UniquenessTheorem := uniqueness
#print axioms MaximalRelevantVariables.Uniqueness.uniqueness
```

The [Linux verification script](scripts/verify-comparator.sh) runs Comparator with external kernels.

## Background

This project builds on [MaximalRelevantVariables](https://github.com/paatai/MaximalRelevantVariables) by reusing the formalization of the sharp numerical bound and extending it to the equality case. See [LICENSE](LICENSE).

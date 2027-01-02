# Can a linear map reverse all distances?

Draw a few points on a rubber sheet and stretch it. Can the farthest points become the closest, the closest the farthest, and the whole order in between be reversed?

**Theorem.** Four distinct points of the plane can have all their distances reversed by a linear map if and only if they are the vertices of a non-flat parallelogram with a diagonal shorter than all its sides. For five distinct points or more, it is never possible, even with a target space of higher dimension.

The Lean theorems are registered with Palomar ([PALOMAR-2027-01-01-000265](https://palomar-registry.org/entry?id=PALOMAR-2027-01-01-000265&version=1), commit 40c030c); this is a mechanical check, not a human review.

Not peer reviewed. No external human review, and no review of the Lean statements by a separate AI system so far. We found this theorem nowhere else, but it is elementary and may be known; we do not claim priority.

| Result | Support | Where |
|---|---|---|
| Four points: exact criterion | proof, Lean `characterization` | `note/note.md`, `InvertingDistances/Plane.lean` |
| Five points: never | proof, Lean `five` | same |
| Exact comparison on 440,406 quadruples of grid points | computation | `code/check.py` |

**Not ours:** the general question, [MathOverflow 279670](https://mathoverflow.net/questions/279670), was answered in Lean by AndrewG179 ([pull request 202188](https://github.com/lefttosolve2/open-math-agents/pull/202188)) and by Jacob Gadikian ([pull request 207571](https://github.com/lefttosolve2/open-math-agents/pull/207571)) on Left to Solve: in dimension N, every affinely independent configuration of at most N + 1 points can be reversed, and there are open sets of larger configurations for which this is impossible. Their results are neither used nor reproved here.

## Build

```
lake exe cache get
lake build
```

`Challenge.lean` states the two theorems with `sorry`, as the Palomar comparison requires; `Solution.lean` gathers their proofs, and there is no other `sorry`.

Lean 4.36.0, Mathlib v4.36.0. Axioms: propext, Classical.choice, Quot.sound (`lake_build_axioms.txt`). The definitions `Reverses` and `Good` are in `InvertingDistances/Basic.lean`.

`python3 code/check.py` runs the exact comparison (`--small` for the first grid only).

## Contributions

Valentin Strach directed the work and decided what to publish. Claude Opus 5.6 (Anthropic) found the argument and wrote the proofs, the program, the Lean code and the texts.

An article in French, with an interactive figure: [progresser-en-maths.com](https://progresser-en-maths.com/inverser-les-distances/). Licence: Apache 2.0.

Archive, all versions: https://doi.org/10.5281/zenodo.25692321 (version 1.0.0: https://doi.org/10.5281/zenodo.25692322).

Preprint: V. Strach, [alphaXiv 2612.reversing-distances](https://www.alphaxiv.org/abs/2612.reversing-distances), [doi.org/10.83249/jye6-dm82](https://doi.org/10.83249/jye6-dm82). It has not been peer reviewed.

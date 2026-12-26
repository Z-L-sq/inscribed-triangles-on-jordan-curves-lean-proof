# Inscribed triangles on Jordan curves

**A Lean 4 proof of the sharp two-point bound for every triangle shape**

[ZLsq](https://github.com/Z-L-sq)

[![Verify Lean proofs](https://github.com/Z-L-sq/inscribed-triangles-on-jordan-curves-lean-proof/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Z-L-sq/inscribed-triangles-on-jordan-curves-lean-proof/actions/workflows/verify.yml)
[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-35556b)](lean-toolchain)
[![Mathlib v4.24.0](https://img.shields.io/badge/Mathlib-v4.24.0-35556b)](lake-manifest.json)

Given a triangle and three distinct points on a Jordan curve, can an inscribed copy of the triangle have a vertex at one of those points? **Yes, for every nondegenerate triangle. Two marked points need not suffice.**

[Read the exact statement](Audit.lean#L8-L21) · [Browse the proof](Triangle.lean) · [Open the single-file proof](standalone/TriangleLean.lean) · [Verify locally](#verification)

## Theorem

Fix a nondegenerate triangle $T$. A point of a Jordan curve $J$ is *exceptional* if it occurs in no triple of distinct points of $J$ forming a triangle similar to $T$. Write $E_T(J)$ for the set of exceptional points.

$$
\forall T\quad
\max_{J\,\text{a Jordan curve}} |E_T(J)| = 2.
$$

The upper bound holds on **every** Jordan curve. For **each** prescribed shape there is a curve attaining it, with exceptional set exactly $\{-1,1\}$ in the complex plane.

Both orientations are allowed. The marked point may play any vertex role. Only the vertices must lie on the curve. There is no smoothness, convexity or cyclic-order assumption.

## Extending Meyerson’s theorem

[Meyerson’s theorem](https://doi.org/10.4064/fm-110-1-1-9) gives the two-point bound for equilateral triangles (Corollary 3). The conjecture addressed here is that the same bound holds for every prescribed triangle shape. This repository proves the conjecture in that form and establishes sharpness for each shape.

[Schwartz’s 2019 discussion, pp. 2–3](https://arxiv.org/pdf/1908.08174v1#page=2) distinguishes this vertex question from a stronger requirement involving a connected family of gracefully inscribed triangles. The [withdrawn preprint](https://arxiv.org/abs/1908.08174) is cited for context only. The formal proof makes no claim about such a family.

## Proof entry points

| Lean declaration | What it proves |
| --- | --- |
| [`Audit.checked`](Audit.lean#L8-L21) | The bound and sharpness in terms of a continuous injection from the circle and a common positive scale factor for all three distances. |
| [`Tri.three_points`](Triangle.lean#L42) | At least one of any three distinct marks occurs as a vertex. |
| [`Tri.general_bound`](Triangle.lean#L60) | The upper bound extends to compact, path-connected planar sets that remain preconnected after deleting any one point. |
| [`Tri.exact_pair`](Triangle.lean#L72) | For each shape, a Jordan curve realizes precisely the exceptional pair $\{1,-1\}$. |
| [`Tri.fixed_triangle`](Triangle.lean#L78) | Combines the universal upper bound with a curve attaining equality for the given triangle. |

The [similarity criterion](Tri/MetricShape.lean) relates side lengths to the two complex orientations. The main argument uses [continuous logarithms on punctured faces](Tri/Faces.lean), [gluing along rows and columns](Tri/Strips.lean) and [recurrence of rotations](Tri/Rotate.lean). The [sharpness construction](Tri/Sharp.lean) uses a [curve with two cusps](Tri/Cusp.lean).

## Verification

With [elan](https://github.com/leanprover/elan) and Git installed, run the following commands. The toolchain and dependency commits are pinned.

```sh
git clone https://github.com/Z-L-sq/inscribed-triangles-on-jordan-curves-lean-proof.git
cd inscribed-triangles-on-jordan-curves-lean-proof
lake exe cache get
lake build
lake env lean -j2 -t0 Audit.lean
```

The final command displays the expanded theorem and the axioms of seven declarations. The main theorem reports

```text
'Audit.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For a separate check using only Mathlib imports, run `lake env lean -j2 -t0 standalone/TriangleLean.lean`. The standalone file declares the same theorems as the modular build. Check it in a separate Lean invocation.

[Continuous integration](.github/workflows/verify.yml) builds the project, checks both forms and compares their theorem statements and axiom reports.

## Attribution

Proof and Lean formalization by [ZLsq](https://github.com/Z-L-sq), with AI assistance in proof development and formalization. [Citation metadata](CITATION.cff).
